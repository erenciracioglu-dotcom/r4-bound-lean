module

public import FourTermBound.DVCXOpen

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasurableSpace Y] [BorelSpace Y] {μ ν : Measure Y} [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] {ε : ℝ}

lemma SmoothBound.set_le (h : SmoothBound μ ν ε) (s : Set Y) :
    μ.real s ≤ ν.real s + ε := by
  by_contra! he
  have ht : ν s < ENNReal.ofReal (μ.real s - ε) :=
    (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν s)).mpr (lt_sub_iff_add_lt.mpr he)
  obtain ⟨U,hs,ho,hu⟩ := s.exists_isOpen_lt_of_lt _ ht
  exact ((lt_sub_iff_add_lt.mp (ENNReal.toReal_lt_of_lt_ofReal hu))).not_ge
    ((measureReal_mono hs).trans (h.open_le ho))

omit [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] [BorelSpace Y] in
lemma layer_integrable (μ : Measure Y) [IsFiniteMeasure μ] (f : Y → ℝ) :
    IntegrableOn (fun t => μ.real {y | t ≤ f y}) (Set.Ioc 0 2) volume := by
  have hm : Antitone (fun t => μ.real {y | t ≤ f y}) :=
    fun _ _ ht => measureReal_mono (fun y hy => ht.trans hy)
  apply (integrableOn_const (C:=μ.real Set.univ) (by rw [Real.volume_Ioc]; finiteness)).mono' hm.measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro t
  rw [Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
  exact measureReal_mono (Set.subset_univ _)

lemma SmoothBound.positive (h : SmoothBound μ ν ε) {f : Y → ℝ}
    (hm : Measurable f) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 2) :
    (∫ y, f y ∂μ) ≤ (∫ y, f y ∂ν) + 2*ε := by
  have he (ρ : Measure Y) [IsFiniteMeasure ρ] :
      (∫ y, f y ∂ρ) = ∫ t in Set.Ioc (0:ℝ) 2, ρ.real {y | t ≤ f y} := by
    have hi : Integrable f ρ :=
      (integrable_const (2:ℝ)).mono' hm.aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by
          rw [Real.norm_eq_abs,abs_of_nonneg (hf y).1]; exact (hf y).2)
    exact hi.integral_eq_integral_Ioc_meas_le (Filter.Eventually.of_forall fun y => (hf y).1)
      (Filter.Eventually.of_forall fun y => (hf y).2)
  rw [he μ,he ν]
  have hi : IntegrableOn (fun _ => ε) (Set.Ioc (0:ℝ) 2) volume := integrableOn_const (by rw [Real.volume_Ioc]; finiteness)
  have hl := setIntegral_mono_on (layer_integrable μ f) ((layer_integrable ν f).add hi)
    measurableSet_Ioc (fun t _ => h.set_le {y | t ≤ f y})
  simp only [Pi.add_apply] at hl
  rw [integral_add (layer_integrable ν f) hi,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc] at hl
  norm_num at hl
  exact hl

theorem SmoothBound.transfer (h : SmoothBound μ ν ε) (he : μ.real Set.univ = ν.real Set.univ)
    {f : Y → ℝ} (hm : Measurable f) (hf : ∀ y, |f y| ≤ 1) :
    (∫ y, f y ∂μ) - (∫ y, f y ∂ν) ≤ 2*ε := by
  have hi (ρ : Measure Y) [IsFiniteMeasure ρ] : Integrable f ρ :=
    (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hf y)
  have ht := h.positive (hm.add (measurable_const (a:=(1:ℝ))))
    (fun y => by change 0 ≤ f y+1 ∧ f y+1 ≤ 2; constructor <;> linarith only [abs_le.mp (hf y)])
  simp only [Pi.add_apply,integral_add (hi _) (integrable_const _),integral_const,he] at ht
  linarith only [ht]

end CX
end FourTerm
