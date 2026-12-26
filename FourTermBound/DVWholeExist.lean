module

public import FourTermBound.DVWholeMeasure

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover Cover.Block
open scoped ENNReal

namespace Whole
variable {α ι γ σ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype γ]
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {X : σ → ι × γ → ℝ} {W : σ → ℝ≥0∞}

variable {r : Finset (Free e × γ → ℤ)} {g : γ → (α → ℝ) → ℝ}

theorem exists_average (h : (left e R).det ≠ 0) (hM : M.det ≠ 0) :
    ∃ ν : Measure (ι × γ → ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ q ∂ν, ∀ i, (real R).mulVec (take q i) = 0) ∧
    ∀ (f : γ → (ι → ℝ) → ℝ) (g : γ → (α → ℝ) → ℝ),
      (∀ i, Continuous (f i)) → (∀ i, HasCompactSupport (f i)) → (∀ i v, 0 ≤ f i v) →
      (∀ i, picked e R (f i) = g i) →
      ∀ (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ),
        (∫⁻ q, total M f X W (v + q) ∂ν) = outer R M g X W v := by
  obtain ⟨r,hr⟩ := shifts (invert γ h) (wide γ (right e R))
  have hp := law_prob (positive (invert γ h) hr).1
  have hm := (move_cont e R M).measurable
  refine ⟨(law r).map (move e R M),(Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr hp,?_,?_⟩
  · apply ae_all_iff.mpr
    intro i
    have hc : Continuous (fun q : ι × γ → ℝ => (real R).mulVec (take q i)) :=
      continuous_const.matrix_mulVec (continuous_take i)
    rw [ae_map_iff hm.aemeasurable (isClosed_eq hc continuous_const).measurableSet]
    exact Filter.Eventually.of_forall fun q => move_fixed h M q i
  intro f g hf hk hn hg X W v
  have hi : Measurable (fun q => total M f X W (v+q)) :=
    (total_meas M hf X W).comp (measurable_const.add measurable_id)
  rw [lintegral_map hi hm]
  exact average h hr hM hf hk hn hg X W v

end Whole
end FiberSum.Split
end FourTerm
