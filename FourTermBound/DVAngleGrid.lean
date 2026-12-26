module

public import FourTermBound.DVProjectedScore

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

open Fejer Fourier


def order (b : ℝ) := ⌈exp (10*b)⌉₊
def band (b : ℝ) (k : ℕ) := rows (points (order b) k)
def tiny (b : ℝ) (k : ℕ) := exp (-(100*b*(1+k)))

lemma order_pos (b : ℝ) : 0 < order b :=
  Nat.cast_pos (α:=ℝ) |>.mp ((exp_pos _).trans_le (Nat.le_ceil _))

lemma order_le (hb : 100 ≤ b) : (order b:ℝ) ≤ exp (11*b) := by
  apply (Nat.ceil_lt_add_one (exp_pos (10*b)).le).le.trans
  rw [show 11*b=10*b+b by ring,exp_add]
  linarith only [one_le_exp (show 0 ≤ 10*b by linarith only [hb]),
    mul_le_mul_of_nonneg_left (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b])
      (exp_pos (10*b)).le]

lemma band_height (hb : 100 ≤ b) {u : Pt k} (hu : u ∈ band b k) :
    smallRow u (exp (11*b)) :=
  fun i => (rows_bound hu i).trans (order_le hb)

lemma band_size (hb : 100 ≤ b) (k : ℕ) : ((band b k).card:ℝ) ≤ exp (22*b*k) := by
  unfold band rows
  apply (Nat.cast_le.mpr card_image_le).trans
  rw [card_product,Fourier.size,Nat.cast_mul,Nat.cast_pow]
  apply (mul_self_le_mul_self (by positivity)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (order_le hb) k)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith

lemma remainder (hb : 100 ≤ b) (k : ℕ) (hr : exp (-(b/2)) ≤ r) :
    2*exp (-b) + ((band b k).card:ℝ)*(2*tiny b k) < r/100 := by
  have hh : ((band b k).card:ℝ)*tiny b k ≤ exp (-b) := by
    apply (mul_le_mul_of_nonneg_right (band_size hb k) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hb,mul_nonneg (by linarith only [hb] : 0 ≤ b) (Nat.cast_nonneg (α:=ℝ) k)]
  have he : 400 < exp (b/2) := by
    rw [show b/2=b/4+b/4 by ring,exp_add]
    nlinarith only [add_one_le_exp (b/4),hb]
  have hp := mul_lt_mul_of_pos_right he (exp_pos (-b))
  rw [← exp_add,show b/2+ -b = -(b/2) by ring] at hp
  linarith only [hh,hp,hr]

end Signal
end FourTerm
