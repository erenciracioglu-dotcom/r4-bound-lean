module

public import FourTermBound.DVCXLayer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}


instance cube_probability (m : ℕ) : IsProbabilityMeasure (cubeLaw m) where
  measure_univ := by
    rw [cubeLaw,Measure.restrict_apply_univ,Real.volume_Icc_pi]
    simp

lemma push_smooth {u v : Vec m → Vec a × Vec b} (hu : Measurable u) (hv : Measurable v)
    (h : ∀ F : Trial a b, ContDiff ℝ 1 F → (∀ y, |F y| ≤ 1) →
      (∫ x, F (u x) ∂cubeLaw m) - (∫ x, F (v x) ∂cubeLaw m) ≤ ε)
    {F : Trial a b} (hf : Allowed F) :
    (∫ x, F (u x) ∂cubeLaw m) - (∫ x, F (v x) ∂cubeLaw m) ≤ 2*ε := by
  have hs : SmoothBound ((cubeLaw m).map u) ((cubeLaw m).map v) ε := by
    intro G hd hb
    rw [integral_map hu.aemeasurable hd.continuous.measurable.aestronglyMeasurable,
      integral_map hv.aemeasurable hd.continuous.measurable.aestronglyMeasurable,add_comm]
    exact sub_le_iff_le_add.mp (h G hd hb)
  have he : ((cubeLaw m).map u).real Set.univ = ((cubeLaw m).map v).real Set.univ := by
    simp only [measureReal_def,Measure.map_apply hu MeasurableSet.univ,
      Measure.map_apply hv MeasurableSet.univ,Set.preimage_univ]
  have ht := hs.transfer he hf.1 hf.2
  rwa [integral_map hu.aemeasurable hf.1.aestronglyMeasurable,
    integral_map hv.aemeasurable hf.1.aestronglyMeasurable] at ht

end CX
end FourTerm
