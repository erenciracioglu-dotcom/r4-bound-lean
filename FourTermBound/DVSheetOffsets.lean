module

public import FourTermBound.DVMaskAction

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
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R₀ : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {wt : σ → ℝ≥0∞} {X : σ → ι × γ → ℝ}

variable {τ : Type} [Fintype τ] {R : τ → ι × γ → ℤ}
  {C : σ → (ι × γ → ℤ) → ℝ≥0∞}

variable [MeasurableSpace τ] [MeasurableSingletonClass τ] [Nonempty τ]

def phases (R : τ → ι × γ → ℤ) (u : (ι × γ → ℝ) × τ) := u.1 + lift (R u.2)

def phaseLaw (R : τ → ι × γ → ℤ) : Measure (ι × γ → ℝ) :=
  ((Fintype.card τ:ℝ≥0∞)⁻¹ • (volume.restrict (cube (ι × γ))).prod
    (Measure.count (α:=τ))).map (phases R)

omit [Fintype ι] [Fintype γ] [DecidableEq γ] [Nonempty τ] in
lemma phases_meas (R : τ → ι × γ → ℤ) : Measurable (phases R) :=
  measurable_fst.add ((measurable_of_countable (fun i => lift (R i))).comp measurable_snd)

omit [DecidableEq γ] in
lemma phases_prob (R : τ → ι × γ → ℤ) : IsProbabilityMeasure (phaseLaw R) := by
  constructor
  rw [phaseLaw,Measure.map_apply (phases_meas R) MeasurableSet.univ,Set.preimage_univ]
  change (Fintype.card τ:ℝ≥0∞)⁻¹ * ((volume.restrict (cube (ι × γ))).prod
    (Measure.count (α:=τ))) Set.univ = 1
  have hh := Measure.prod_prod (μ:=volume.restrict (cube (ι × γ)))
    (ν:=Measure.count (α:=τ)) Set.univ Set.univ
  rw [Set.univ_prod_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    cube_volume,one_mul] at hh
  rw [hh,show Measure.count (Set.univ : Set τ) = (Fintype.card τ:ℝ≥0∞) by simp,
    ENNReal.inv_mul_cancel (by positivity) (by simp)]

omit [DecidableEq γ] [Nonempty τ] in
lemma phases_formula (R : τ → ι × γ → ℤ) {g : (ι × γ → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, g v ∂phaseLaw R) = (Fintype.card τ:ℝ≥0∞)⁻¹ *
      ∫⁻ u in cube (ι × γ), ∑' i, g (u+lift (R i)) := by
  rw [phaseLaw,lintegral_map hg (phases_meas R),lintegral_smul_measure,smul_eq_mul,
    lintegral_prod (fun a => g (phases R a)) (hg.comp (phases_meas R)).aemeasurable]
  simp_rw [lintegral_count]
  rfl

end Whole
end FiberSum.Split
end FourTerm
