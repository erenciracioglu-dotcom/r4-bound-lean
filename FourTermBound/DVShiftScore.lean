module

public import FourTermBound.DVShiftMean
public import FourTermBound.DVFejer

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

variable {ι : Type} {u : Finset ι}

lemma bound (T : ι → ℂ) (f : ι → ℂ) (h : ∀ i ∈ u, ‖f i‖ ≤ 1)
    (hδ : 0 ≤ δ) (ha : ∀ i ∈ u, δ ≤ ‖T i‖ → f i = 1) :
    ‖(∑ i ∈ u, T i * f i) - ∑ i ∈ u, T i‖ ≤ u.card * (2*δ) := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply le_trans _ (show (∑ _i ∈ u, 2*δ) = (u.card:ℝ)*(2*δ) by rw [sum_const,nsmul_eq_mul]).le
  apply sum_le_sum
  intro i hi
  by_cases he : δ ≤ ‖T i‖
  · rw [ha i hi he,mul_one,sub_self,norm_zero]
    positivity
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  linarith only [he,mul_le_of_le_one_right (norm_nonneg (T i)) (h i hi)]

lemma retains {A B : ℂ} {x y w : ℝ} (hx : ‖(x:ℂ)-A‖ ≤ ε)
    (hy : ‖(y:ℂ)-B‖ ≤ ε) (h : ‖A-B‖ ≤ w) :
    y-(2*ε+w) ≤ x := by
  have hz := (norm_sub_le ((x:ℂ)-A) ((y:ℂ)-B)).trans (add_le_add hx hy)
  have he : ‖((x:ℂ)-(y:ℂ))‖ ≤ 2*ε+w := by
    rw [show (x:ℂ)-y = (((x:ℂ)-A) - ((y:ℂ)-B))+(A-B) by ring]
    apply (norm_add_le _ _).trans
    linarith only [hz,h]
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at he
  linarith only [(abs_le.mp he).1]

lemma swap_sum {T : ι → β → ℂ} (u : Finset ι) :
    cavg s (fun j => ∑ i ∈ u, T i j) = ∑ i ∈ u, cavg s (T i) := by
  simp only [cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

end Signal
end FourTerm
