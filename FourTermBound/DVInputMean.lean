module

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

omit [DecidableEq γ] [Fintype γ] in
lemma continuous_coords (c : Vec d) :
    Continuous (S.coordsAt (n:=n) c) := by
  apply continuous_pi
  intro p
  have hh : Continuous (fun Z : Space W (Var n) => ordinary Z p.1) := by
    apply continuous_pi
    intro k
    unfold ordinary
    have hz : Continuous (fun Z : Space W (Var n) => Z.val p.1.val.1 p.1.val.2 k) :=
      (continuous_apply k).comp ((continuous_apply _).comp
        ((continuous_apply _).comp continuous_subtype_val))
    split
    · exact hz.div_const _
    exact hz
  exact (continuous_apply p.2).comp
    (S.coords.continuous_of_finiteDimensional.comp (hh.sub continuous_const))

variable [Countable σ]

lemma measurable_of_total (hf : ∀ i, Continuous (f i)) (hn : ∀ Z, 0 ≤ F Z)
    (he : ∀ Z, ENNReal.ofReal (F Z) = Whole.total M f X wt (S.coordsAt c Z)) :
    Measurable F := by
  have hh := (Whole.total_meas M hf X wt).comp (S.continuous_coords (n:=n) c).measurable
  have ht : F = fun Z => (Whole.total M f X wt (S.coordsAt c Z)).toReal :=
    funext fun Z => by rw [← he,ENNReal.toReal_ofReal (hn Z)]
  rw [ht]
  exact hh.ennreal_toReal

theorem full_mean (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1)
    (hw : (∑' s, wt s) ≠ ⊤) (hF : ∀ Z, 0 ≤ F Z)
    (he : ∀ Z, ENNReal.ofReal (F Z) = Whole.total M f X wt (S.coordsAt c Z)) :
    ShiftMean F (∑' s, wt s).toReal := by
  let ν := volume.restrict (cube (Mono n × γ))
  have hν : IsProbabilityMeasure ν := by
    constructor
    rw [show ν = _ from rfl,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,cube_volume]
  let g := fun u : Mono n × γ → ℝ => S.polarize (action M u)
  have hg : Measurable g := S.polarize_cont.measurable.comp (by unfold action; fun_prop)
  refine ⟨ν.map g,(Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr hν,fun Z => ?_⟩
  have ha : Measurable (fun Y => F (Z+Y)) := (S.measurable_of_total hf hF he).comp (measurable_const.add measurable_id :
    Measurable (fun x => Z+x))
  have hv : (∫⁻ Y, ENNReal.ofReal (F (Z+Y)) ∂ν.map g) = ∑' s, wt s := by
    have ht : Measurable (fun Y => ENNReal.ofReal (F (Z+Y))) :=
      ENNReal.continuous_ofReal.measurable.comp ha
    rw [lintegral_map ht hg]
    unfold g
    simp_rw [he,S.translated]
    exact Whole.mass_total hm hf hn hp X wt _
  have ht : 0 ≤ᵐ[ν.map g] fun Y => F (Z+Y) := Filter.Eventually.of_forall fun _ => hF _
  refine ⟨⟨ha.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal ht).mpr (hv.trans_lt
    (lt_top_iff_ne_top.mpr hw))⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae ht ha.aestronglyMeasurable,hv]

end RealAxes
end DL
end FourTerm
