module

public import FourTermBound.DVCXModel
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.Regular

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


def SmoothBound (μ ν : Measure Y) (ε : ℝ) : Prop :=
  ∀ f : Y → ℝ, ContDiff ℝ 1 f → (∀ y, |f y| ≤ 1) →
    (∫ y, f y ∂μ) ≤ (∫ y, f y ∂ν) + ε

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem open_limit {U : Set Y} (hu : IsOpen U) :
    ∃ g : ℕ → Y → ℝ, (∀ n, ContDiff ℝ 1 (g n)) ∧ (∀ n y, |g n y| ≤ 1) ∧
      ∀ y, Tendsto (fun n => g n y) atTop (nhds (U.indicator (1 : Y → ℝ) y)) := by
  obtain ⟨f,hU,hd,hm⟩ := hu.exists_contDiff_support_eq (n:=1)
  have hf (y : Y) : 0 ≤ f y ∧ f y ≤ 1 := hm (Set.mem_range_self y)
  refine ⟨fun n y => 1-(1-f y)^n,fun n => ?_,fun n y => ?_,fun y => ?_⟩
  · exact contDiff_const.sub ((contDiff_const.sub (by simpa using hd : ContDiff ℝ 1 f)).pow n)
  · have hz := sub_nonneg.mpr (hf y).2
    have hh := pow_le_one₀ hz (sub_le_self _ (hf y).1) (n:=n)
    rw [abs_of_nonneg (sub_nonneg.mpr hh)]
    exact sub_le_self _ (pow_nonneg hz _)
  by_cases hy : y ∈ U
  · have hp : 0 < f y := lt_of_le_of_ne (hf y).1 (Ne.symm (by
      rw [← hU] at hy
      exact hy))
    rw [Set.indicator_of_mem hy,Pi.one_apply]
    simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (hf y).2)
        (sub_lt_self 1 hp))
  have hz : f y = 0 := by
    by_contra he
    exact hy (hU ▸ (show y ∈ Function.support f from he))
  simpa only [hz,sub_zero,one_pow,sub_self,Set.indicator_of_notMem hy] using
    (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))

lemma SmoothBound.open_le (h : SmoothBound μ ν ε) {U : Set Y} (hu : IsOpen U) :
    μ.real U ≤ ν.real U + ε := by
  obtain ⟨g,hd,hc,hl⟩ := open_limit hu
  have lt (ρ : Measure Y) [IsFiniteMeasure ρ] :
      Tendsto (fun n => ∫ y, g n y ∂ρ) atTop (nhds (ρ.real U)) := by
    rw [← integral_indicator_one hu.measurableSet]
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => (hd n).continuous.measurable.aestronglyMeasurable
    · exact integrable_const _
    · exact fun n => Filter.Eventually.of_forall fun y => by rw [Real.norm_eq_abs]; exact hc _ _
    exact Filter.Eventually.of_forall hl
  exact le_of_tendsto_of_tendsto' (lt μ) ((lt ν).add_const ε) fun n => h (g n) (hd n) (hc n)

end CX
end FourTerm
