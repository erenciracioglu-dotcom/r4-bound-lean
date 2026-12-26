module

public import FourTermBound.DVAmp

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

open Pack
variable {R₀ B₀ H : ℝ} {c : Pt k} {x : Vec k}

lemma residual_mul (z : ℤ) (x : ℝ) :
    |residual (z*x)| ≤ |(z:ℝ)| * |residual x| := by
  apply (residual_le _ (z*nearest x)).trans
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact le_rfl

lemma residual_row (c : Pt k) (x : Vec k) :
    |residual (rowValue c x)| ≤ ∑ j, |(c j:ℝ)| * |residual (x j)| := by
  apply (residual_le _ (∑ j, c j * nearest (x j))).trans
  rw [rowValue,Int.cast_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [Int.cast_mul,← mul_sub,abs_mul]
  exact le_rfl

lemma angle_sum (hc : smallRow c B₀) (hB : 0 ≤ B₀) (hh : 0 ≤ H)
    (h : ∀ j, H*|residual (x j)| ≤ R₀) :
    H*|residual (rowValue c x)| ≤ k*(B₀*R₀) := by
  apply (mul_le_mul_of_nonneg_left (residual_row _ _) hh).trans
  rw [mul_sum]
  have he (j) : H*(|(c j:ℝ)| * |residual (x j)|) ≤ B₀*R₀ := by
    rw [mul_left_comm]
    exact mul_le_mul (hc j) (h j) (mul_nonneg hh (abs_nonneg _)) hB
  simpa only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] using
    sum_le_sum (s:=univ) (fun j _ => he j)

lemma angle_combination {z : ℤ} {y : ℝ} (hc : smallRow c B₀) (hz : |(z:ℝ)| ≤ B₀)
    (hh : 0 ≤ H) (h : ∀ j, H*|residual (x j)| ≤ R₀) (hy : H*|residual y| ≤ R₀) :
    H * |residual (rowValue c x - z*y)| ≤ ((k:ℝ)+1)*(B₀*R₀) := by
  have hB := (abs_nonneg _).trans hz
  apply (mul_le_mul_of_nonneg_left (residual_sub _ _) hh).trans
  rw [mul_add,add_mul,one_mul]
  apply add_le_add (angle_sum hc hB hh h)
  apply (mul_le_mul_of_nonneg_left (residual_mul z y) hh).trans
  rw [mul_left_comm]
  exact mul_le_mul hz hy (mul_nonneg hh (abs_nonneg _)) hB

end DJ
end FourTerm
