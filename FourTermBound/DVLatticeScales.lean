module

public import FourTermBound.DVLatticeNormalization

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

lemma cost_bound {b : ℝ} (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b) (hn : n ≤ d) :
    cost d n * (d+2:ℝ)^2 ≤ exp (b^3) := by
  have h₁ : 6*(d:ℝ)+6 ≤ exp (7*b) := by linarith only [hd,hb,add_one_le_exp (7*b)]
  have h₂ : (d+2:ℝ) ≤ exp (7*b) := by linarith only [hd,hb,h₁]
  rw [cost]
  apply (mul_le_mul (pow_le_pow_left₀ (by positivity) h₁ n)
    (pow_le_pow_left₀ (by positivity) h₂ 2) (by positivity) (by positivity)).trans
  rw [← pow_add,← exp_nat_mul,exp_le_exp]
  have h₃ : ((n+2:ℕ):ℝ) ≤ 2*b := by
    push_cast
    linarith only [hb,hd,show (n:ℝ) ≤ d by exact_mod_cast hn]
  apply (mul_le_mul_of_nonneg_right h₃ (by linarith only [hb])).trans
  linarith only [mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ b^2),
    show 0 ≤ b^2 by positivity]


namespace System
variable {r : ℕ} {W : Kernel d}
  (F : System (perp W) n) (G : System F.core r) {v : ℝ}


def scale (v : ℝ) (i : Fin n) : ℝ := ⌈v / F.length i⌉₊

lemma scale_lower (hv : 0 < v) (i) : 1 ≤ F.scale v i := by
  have he : 0 < ⌈v / F.length i⌉₊ := Nat.ceil_pos.mpr (div_pos hv (F.pos i))
  unfold scale
  exact_mod_cast (show 1 ≤ ⌈v / F.length i⌉₊ from he)

lemma scale_length (v : ℝ) (i) : v ≤ F.scale v i * F.length i :=
  (div_le_iff₀ (show 0 < F.length i from F.pos i)).mp (Nat.le_ceil _)

lemma column_bound (hv : 0 < v) (i) (h : 2 ≤ F.scale v i) :
    F.scale v i * ‖F.extra (point (unit i))‖ ≤ 2*v := by
  have hp : 0 < F.length i := F.pos i
  have hs : F.scale v i < v / F.length i + 1 := Nat.ceil_lt_add_one (by positivity)
  rw [norm_extra]
  have hh : F.scale v i ≤ 2*(v/F.length i) := by linarith only [h,hs]
  apply (mul_le_mul_of_nonneg_right hh hp.le).trans
  rw [mul_assoc,div_mul_cancel₀ _ hp.ne']

lemma row_bound (hv : 0 < v) (i) :
    (∑ j, |(F.row i j:ℝ)|) * v ≤ (cost d n * (d+2:ℝ)^2) * F.scale v i := by
  have hs := zero_le_one.trans (F.scale_lower hv i)
  apply (mul_le_mul_of_nonneg_left (F.scale_length v i) (sum_nonneg fun _ _ => abs_nonneg _)).trans
  rw [mul_comm (F.scale v i),← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hs
  rw [sum_mul]
  apply (sum_le_sum fun j _ => F.read_length i j).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (cost_one d n))
  nlinarith [Nat.cast_nonneg (α:=ℝ) d]

end System
end Lattice
end DL
end FourTerm
