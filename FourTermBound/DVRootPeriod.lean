module

public import FourTermBound.DVRootShift
public import FourTermBound.DVPeriodicCell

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

lemma deck_sum (v : Mono n × γ → ℝ) (k : Mono n × γ → ℤ) :
    Whole.total M f X wt (v+action M (lift k)) = Whole.total M f X wt v := by
  unfold Whole.total
  apply tsum_congr
  intro s
  rw [← (Equiv.subRight k).tsum_eq (fun h => ENNReal.ofReal
    (Whole.entry M f (v+action M (lift k)+X s) h))]
  simp only [Equiv.subRight_apply,Whole.entry_shift]

def overRoot (M : Matrix γ γ ℝ) (f : γ → (Mono n → ℝ) → ℝ)
    (X : σ → Mono n × γ → ℝ) (wt : σ → ℝ≥0∞)
    (v : Mono n × γ → ℝ) (u : γ → ℝ) :=
  Whole.total M f X wt (v+atConstant n (M.mulVec u))

theorem over_periodic (v : Mono n × γ → ℝ) (u : γ → ℝ) (k : γ → ℤ) :
    overRoot M f X wt v (u+lift k) = overRoot M f X wt v u := by
  rw [overRoot,mulVec_add,at_plus,← act_constant (M:=M) (lift k),lift_constant,← add_assoc,deck_sum]
  rfl

variable [Countable σ]

lemma over_measurable (hf : ∀ i, Continuous (f i)) (v : Mono n × γ → ℝ) :
    Measurable (overRoot M f X wt v) := by
  have hh : Continuous (fun u => atConstant n (M.mulVec u)) := by
    apply continuous_pi
    intro i
    simp only [atConstant]
    split
    · exact (continuous_apply _).comp (continuous_const.matrix_mulVec continuous_id)
    exact continuous_const
  exact (Whole.total_meas M hf X wt).comp (continuous_const.add hh).measurable

theorem over_equal (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (Z Y : Space W (Var n))
    (he : ∀ s t, (s ≠ none ∨ t ≠ none) → Z.val s t = Y.val s t) :
    (∫⁻ u in cube γ, overRoot M f X wt (S.coordsAt c Z) u) =
    ∫⁻ u in cube γ, overRoot M f X wt (S.coordsAt c Y) u := by
  let z := S.coords (ordinary Z (mon none none) - ordinary Y (mon none none))
  let t := M⁻¹.mulVec z
  have ht : M.mulVec t = z := by
    rw [show t = M⁻¹.mulVec z from rfl,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hm),one_mulVec]
  rw [← periodic_integral (f:=overRoot M f X wt (S.coordsAt c Y)) (over_measurable hf _) (over_periodic _) t]
  apply lintegral_congr_ae
  filter_upwards with u
  rw [overRoot,overRoot,mulVec_add,ht,at_plus,← add_assoc,S.difference_root _ _ he]

end RealAxes
end DL
end FourTerm
