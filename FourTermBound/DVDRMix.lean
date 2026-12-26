module

public import FourTermBound.DVDRSubstitute

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Y} [SFinite ν]

structure Averaged (ν : Measure Y) (f : Y → ℝ) (c : ℝ) : Prop extends Expected ν f c where
  cap : (∫ y, ‖f y‖ ∂ν) ≤ 1

theorem mix {F : Ω → Y → ℝ} {c : Ω → ℝ} (hm : Measurable (Function.uncurry F))
    (he : ∀ᵐ x ∂μ, Averaged ν (F x) (c x)) :
    Averaged ν (fun y => ∫ x, F x y ∂μ) (∫ x, c x ∂μ) := by
  have hn := (integrable_prod_iff (μ:=μ) (ν:=ν) hm.aestronglyMeasurable)
  have h₁ : Integrable (Function.uncurry F) (μ.prod ν) := by
    apply hn.mpr
    refine ⟨he.mono fun x hx => hx.finite,?_⟩
    apply (integrable_const (1:ℝ)).mono' hm.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable
    apply he.mono
    intro x hx
    rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
    exact hx.cap
  refine ⟨⟨h₁.integral_prod_right,?_⟩,?_⟩
  · rw [← integral_integral_swap h₁]
    exact integral_congr_ae (he.mono fun _ hx => hx.value)
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    h₁.integral_norm_prod_right (Eventually.of_forall fun y => norm_integral_le_integral_norm _)).trans
  have h₂ : Integrable (Function.uncurry fun x y => ‖F x y‖) (μ.prod ν) := h₁.norm
  change (∫ y, ∫ x, ‖F x y‖ ∂μ ∂ν) ≤ 1
  rw [← integral_integral_swap h₂]
  apply (integral_mono_ae h₁.integral_norm_prod_left (integrable_const (1:ℝ))
    (he.mono fun _ hx => hx.cap)).trans
  simp

end DR
end FourTerm
