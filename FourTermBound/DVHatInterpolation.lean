module

public import FourTermBound.DVHatProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Hat
open Cubes.Count
variable {M j q : ℕ} {x y a b h r : ℝ} {k : ℤ}

variable {α β : Type} {s : Finset α} {u : Finset β} {B ε : ℝ}

def sample (s : Finset α) (F : α → ℂ) (f : α → β → ℝ) (i : β) :=
  if h : ∃ x ∈ s, f x i ≠ 0 then F h.choose else 0

lemma sample_cap {F : α → ℂ} (f : α → β → ℝ) (hc : ∀ x ∈ s, ‖F x‖ ≤ B)
    (hB : 0 ≤ B) (i : β) : ‖sample s F f i‖ ≤ B := by
  unfold sample
  split
  next h => exact hc _ h.choose_spec.1
  simpa using hB

theorem interpolate {F : α → ℂ} {f : α → β → ℝ} (hε : 0 ≤ ε)
    (hp : ∀ x ∈ s, ∀ i ∈ u, 0 ≤ f x i)
    (ht : ∀ x ∈ s, ∑ i ∈ u, f x i ≤ 1)
    (hu : ∀ x ∈ s, F x ≠ 0 → ∑ i ∈ u, f x i = 1)
    (hd : ∀ x ∈ s, ∀ y ∈ s, ∀ i ∈ u, f x i ≠ 0 → f y i ≠ 0 → ‖F x-F y‖ ≤ ε)
    (x : α) (hx : x ∈ s) :
    ‖F x-∑ i ∈ u, sample s F f i * (f x i:ℂ)‖ ≤ ε := by
  have he : F x = ∑ i ∈ u, F x * (f x i:ℂ) := by
    rw [← mul_sum,← Complex.ofReal_sum]
    by_cases hz : F x = 0
    · simp [hz]
    rw [hu x hx hz,Complex.ofReal_one,mul_one]
  conv_lhs => arg 1; lhs; rw [he]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  have hl (i) (hi : i ∈ u) :
      ‖F x * (f x i:ℂ)-sample s F f i * f x i‖ ≤ ε * f x i := by
    rw [← sub_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hp _ hx _ hi)]
    by_cases hz : f x i = 0
    · simp [hz]
    have h : ∃ z ∈ s, f z i ≠ 0 := ⟨x,hx,hz⟩
    rw [sample,dite_eq_left h]
    exact mul_le_mul_of_nonneg_right (hd x hx _ h.choose_spec.1 i hi hz h.choose_spec.2) (hp _ hx _ hi)
  apply (sum_le_sum hl).trans
  rw [← mul_sum]
  exact mul_le_of_le_one_right hε (ht _ hx)

end Cubes.Hat
end FourTerm
