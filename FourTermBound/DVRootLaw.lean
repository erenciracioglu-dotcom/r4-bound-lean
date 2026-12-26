module

public import FourTermBound.DVRootPeriod
public import FourTermBound.DVMeanShifts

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

abbrev Centers (W : Kernel d) := {z : Vec d // W.mem z}

variable (hc : W.mem c)

def point (hc : W.mem c) (M : Matrix γ γ ℝ) (u : γ → ℝ) : Centers W where
  val := c - S.embed (M.mulVec u)
  property := by
    intro i
    have he := S.inside (M.mulVec u) i
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib]
    exact sub_eq_zero.mpr ((hc i).trans he.symm)

def centerLaw (hc : W.mem c) (M : Matrix γ γ ℝ) :=
  (volume.restrict (cube γ)).map (S.point hc M)

def change (n : ℕ) (c : Vec d) (y : Centers W) := S.recent n c y.val

omit [DecidableEq γ] in
lemma continuous_point (M : Matrix γ γ ℝ) : Continuous (S.point hc M) := by
  apply Continuous.subtype_mk
  exact continuous_const.sub (S.embed.continuous_of_finiteDimensional.comp
    (continuous_const.matrix_mulVec continuous_id))

omit [DecidableEq γ] in
lemma continuous_change (n : ℕ) (c : Vec d) : Continuous (S.change n c) :=
  (S.recent_cont c).comp continuous_subtype_val

omit [DecidableEq γ] in
lemma center_prob (M : Matrix γ γ ℝ) : IsProbabilityMeasure (S.centerLaw hc M) := by
  constructor
  rw [centerLaw,Measure.map_apply (S.continuous_point hc M).measurable MeasurableSet.univ,
    Set.preimage_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,cube_volume]

omit [DecidableEq γ] in
theorem point_coords (Z : Space W (Var n)) (u : γ → ℝ) :
    S.coordsAt c (Z+S.change n c (S.point hc M u)) =
      S.coordsAt c Z + atConstant n (M.mulVec u) := by
  rw [change,recent,translated]
  simp only [point,sub_sub_cancel,S.left]

def averaged (hc : W.mem c) (M : Matrix γ γ ℝ) (F : Space W (Var n) → ℝ) :=
  averagedShifts (S.centerLaw hc M) (S.change n c) F

omit [DecidableEq γ] in
lemma average_eq (M : Matrix γ γ ℝ) (hf : Profile F D b) (Z : Space W (Var n)) :
    Expected (S.centerLaw hc M) (fun y => F (Z+S.change n c y)) (S.averaged hc M F Z) := by
  let _ := S.center_prob hc M
  exact hf.shift_integral (S.continuous_change _ _) _

omit [DecidableEq γ] in
theorem average_mass (M : Matrix γ γ ℝ) (hf : Profile F D b) (hm : ShiftMean F 1) :
    ShiftMean (S.averaged hc M F) 1 := by
  let _ := S.center_prob hc M
  exact hm.average_shifts hf (S.continuous_change _ _)

end RealAxes
end DL
end FourTerm
