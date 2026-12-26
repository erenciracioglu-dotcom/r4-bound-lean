module

public import FourTermBound.DVRootLaw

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

variable (hc : W.mem c) (hp : Profile F D b)
    (he : ∀ Z, ENNReal.ofReal (F Z) = Whole.total M f X wt (S.coordsAt c Z))
include hp he

lemma averaged_formula (Z : Space W (Var n)) :
    S.averaged hc M F Z =
      (∫⁻ u in cube γ, overRoot M f X wt (S.coordsAt c Z) u).toReal := by
  have hi := (S.average_eq hc M hp Z).finite
  rw [← (S.average_eq hc M hp Z).value,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun _ => (hp.cap _).1) hi.aestronglyMeasurable]
  have ht : Measurable (fun y => ENNReal.ofReal (F (Z+S.change n c y))) :=
    (ENNReal.continuous_ofReal.comp
      (hp.cont.comp (continuous_const.add (S.continuous_change n c)))).measurable
  rw [centerLaw,lintegral_map ht (S.continuous_point hc M).measurable]
  simp_rw [he,S.point_coords]
  rfl

variable [Countable σ]

theorem averaged_constant (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i)) :
    independentOfRoot none (S.averaged hc M F) := by
  intro Z Y h
  rw [S.averaged_formula hc hp he,S.averaged_formula hc hp he,
    S.over_equal hm hf Z Y h]

end RealAxes
end DL
end FourTerm
