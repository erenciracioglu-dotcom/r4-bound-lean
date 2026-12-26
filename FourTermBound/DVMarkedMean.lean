module

public import FourTermBound.DVMarkedAverage
public import FourTermBound.DVPolarAverage
public import FourTermBound.DVFundamentalCell

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open DM DM.Cube Grid Cubes Cubes.Count Matrix FiberSum.Cover
variable {γ : Type} {d n j : ℕ} {W : Kernel d}


namespace RealAxes
variable (S : RealAxes W γ)

open MeasureTheory FiberSum.Split
open scoped ENNReal

variable [Fintype γ] [DecidableEq γ]
  {σ : Type} {D : ℕ} {b : ℝ} {c : Vec d}
  {M : Matrix γ γ ℝ} {f : γ → (Mono n → ℝ) → ℝ} {g : γ → (Pos j → ℝ) → ℝ}
  {X : σ → Mono n × γ → ℝ} {wt : σ → ℝ≥0∞} {Y : Table n j}
  {F : Space W (Var n) → ℝ}


open FiberSum.Cover.Block


open FiberSum.Split.Whole
variable [Countable σ] {τ : Type} [Fintype τ] [Nonempty τ]
  {R : τ → Mono n × γ → ℤ} {C : σ → (Mono n × γ → ℤ) → ℝ≥0∞}

theorem mean_masked (hF : Profile F D b) (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1)
    (hu : ∀ s h, ∑' i, C s (h-R i) = (Fintype.card τ:ℝ≥0∞) * wt s)
    (he : ∀ Z, ENNReal.ofReal (F Z) = marked M f X C (S.coordsAt c Z)) :
    ShiftMean F (∑' s, wt s).toReal := by
  let _ : MeasurableSpace τ := ⊤
  have _ : MeasurableSingletonClass τ := ⟨fun _ => trivial⟩
  let g := fun u : Mono n × γ → ℝ => S.polarize (action M u)
  have hg : Measurable g := S.polarize_cont.measurable.comp (by unfold action; fun_prop)
  have hν := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr (phases_prob R)
  refine ⟨_,hν,fun Z => ?_⟩
  apply hF.mean_of_lintegral
  have ht : Measurable (fun Y => ENNReal.ofReal (F (Z+Y))) :=
    (ENNReal.continuous_ofReal.comp (hF.cont.comp (continuous_const.add continuous_id))).measurable
  rw [lintegral_map ht hg]
  unfold g
  simp_rw [he,S.translated]
  exact mean_marked hm hf hn hp hu X _

end RealAxes
end DL
end FourTerm
