module

public import FourTermBound.DVDRWindow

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

lemma off_small {α : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
    {f g : α → ℝ} {s : Set α} {B : ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    (hs : MeasurableSet s) (hB : 0 ≤ B)
    (hb : ∀ z, |f z - g z| ≤ 2)
    (he : ∀ᵐ z ∂ν, z ∉ s → |f z - g z| ≤ B) :
    |(∫ z, f z ∂ν) - ∫ z, g z ∂ν| ≤ B + 2*ν.real s := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have hi : Integrable (s.indicator (1:α → ℝ)) ν :=
    (integrable_const (1:ℝ)).indicator hs
  have ht : Integrable (fun z => B + 2*s.indicator (1:α → ℝ) z) ν :=
    (integrable_const B).add (hi.const_mul _)
  have hl : ∀ᵐ z ∂ν, ‖f z - g z‖ ≤ B + 2*s.indicator (1:α → ℝ) z := by
    apply he.mono
    intro z hz
    rw [Real.norm_eq_abs]
    by_cases h : z ∈ s
    · rw [Set.indicator_of_mem h,Pi.one_apply,mul_one]
      exact (hb z).trans (le_add_of_nonneg_left hB)
    simpa only [Set.indicator_of_notMem h,mul_zero,add_zero] using hz h
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ht hl).trans
  rw [integral_add (integrable_const B)
    (show Integrable (fun z => 2*s.indicator (1:α → ℝ) z) ν from hi.const_mul _),
    integral_const_mul,integral_indicator_one hs,integral_const]
  simp

end DR
end FourTerm
