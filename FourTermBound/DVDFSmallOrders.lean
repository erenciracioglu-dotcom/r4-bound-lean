module

public import FourTermBound.DVDFProductRoom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {B n L : ℝ} {k d : ℕ}

def damping (B : ℝ) := (B^16)⁻¹*((10*B^3)^4)

lemma damp_bound (h : 100 ≤ B) : 0 ≤ damping B ∧ damping B ≤ (B^2)⁻¹ := by
  have hp : 0 < B := by linarith only [h]
  refine ⟨by unfold damping; positivity,?_⟩
  rw [damping,inv_mul_le_iff₀ (by positivity),← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  calc
    _ = 10000*B^14 := by ring
    _ ≤ B^2*B^14 := by gcongr; nlinarith only [h]
    _ = _ := by ring

lemma damp_sum (h : 100 ≤ B) (r : ℕ) :
    ∑ j ∈ range r, damping B ^ (j+1) ≤ 2*(B^2)⁻¹ := by
  obtain ⟨hp,ht⟩ := damp_bound h
  have hm : 2*(B^2)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by nlinarith only [h])]
    nlinarith only [h]
  induction r with
  | zero => rw [range_zero,sum_empty]; positivity
  | succ r ih =>
    rw [sum_range_succ']
    simp only [Nat.zero_add,pow_one]
    have hw (j : ℕ) : damping B ^ (j+1+1) = damping B * damping B ^ (j+1) := pow_succ' _ _
    simp_rw [hw,← mul_sum]
    linarith only [mul_le_of_le_one_right hp (ih.trans hm),ht]

lemma damp_level {ι : Type} (s : Finset ι) (u v f : ι → ℝ) (k : ℕ)
    (hu : ∑ i ∈ s, u i ≤ ((10*B^3)^4)^k)
    (hv : ∑ i ∈ s, v i ≤ ((10*B^3)^4)^k)
    (h : ∀ i ∈ s, |f i| ≤ (B^16)⁻¹^k * (u i+v i)/2) :
    ∑ i ∈ s, |f i| ≤ damping B ^ k := by
  apply (sum_le_sum h).trans
  simp only [div_eq_mul_inv,← sum_mul,← mul_sum,sum_add_distrib]
  rw [damping,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ (B^16)⁻¹^k by positivity),
    mul_le_mul_of_nonneg_left hv (show 0 ≤ (B^16)⁻¹^k by positivity)]

end DF.Tensor
end FourTerm
