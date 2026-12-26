module

public import FourTermBound.DVFejer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Fejer
open Grid Fourier Integral DJ
variable {k d : ℕ} {F : Test d 1} {b r L : ℝ}

structure One (F : Test d 1) (b L : ℝ) where
  freq : Finset (Pt 1)
  T : Pt 1 → Vec d → ℂ
  modes : ∀ u ∈ freq, Mode F b u (T u)
  height : ∀ u ∈ freq, smallRow u (exp (10*L))
  count : (freq.card:ℝ) ≤ exp (20*L)
  estimate : ∀ x z, ‖(F.F x z:ℂ) - ∑ u ∈ freq, T u x * wave (rowValue u z)‖ ≤ exp (-L)

def scale (L : ℝ) := ⌈exp (9*L)⌉₊

lemma lower_scale (L : ℝ) : exp (9*L) ≤ scale L := Nat.le_ceil _

lemma upper_scale (hl : 2 ≤ L) : (scale L:ℝ) ≤ exp (10*L) := by
  apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
  rw [show 10*L = 9*L+L by ring,exp_add]
  have he : 2 ≤ exp L := by linarith only [hl,add_one_le_exp L]
  linarith only [one_le_exp (by linarith only [hl] : 0 ≤ 9*L),
    mul_le_mul_of_nonneg_left he (exp_pos (9*L)).le]

lemma one_count (hl : 2 ≤ L) : ((rows (points (scale L) 1)).card:ℝ) ≤ exp (20*L) := by
  apply le_trans (Nat.cast_le.mpr card_image_le)
  rw [card_product,Fourier.size,Nat.cast_mul,pow_one]
  apply (mul_self_le_mul_self (Nat.cast_nonneg _) (upper_scale hl)).trans
  rw [← exp_add,exp_le_exp]
  exact le_of_eq (by ring)

lemma one_error (hl : 2 ≤ L) (hb : 2*b ≤ L) :
    exp b*exp (-(2*L)) + 1/(exp (-(2*L)))^2*((↑(1:ℕ):ℝ)/scale L) ≤ exp (-L) := by
  have ha : exp b*exp (-(2*L)) ≤ exp (-L)/2 := by
    rw [← exp_add,le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hb,hl]
  have hc : 1/(exp (-(2*L)))^2*((↑(1:ℕ):ℝ)/scale L) ≤ exp (-L)/2 := by
    rw [Nat.cast_one]
    apply le_trans (mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (exp_pos _) (lower_scale L)) (by positivity :
        0 ≤ 1/(exp (-(2*L)))^2))
    rw [sq,← exp_add,one_div,one_div,← exp_neg,← exp_neg,← exp_add,
      le_div_iff₀ (by norm_num)]
    apply le_trans (mul_le_mul_of_nonneg_left
      (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only [hl]
  linarith only [ha,hc]

end Fejer
end FourTerm
