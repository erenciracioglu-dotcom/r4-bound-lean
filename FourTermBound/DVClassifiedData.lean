module

public import FourTermBound.DVClassifiedLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


namespace Classified
variable (R : Classified p w U.W r k o a l) (call : Call p C δ w t I f U)
local notation "v" => chartWidth (B p) w
open DT

open DN
local notation "A" => R.chart call
local notation "XX" => Classes k o a l


lemma scale_eq (i : Fin a ⊕ Fin l) : scale A i = R.base.σ (.inr (.inr i)) := by
  cases i with
  | inl j => exact R.size_left call j
  | inr j => exact R.size_right call j

lemma prod_eq :
    ((∏ i, (R.lottery call).size i) * Lottery.discreteScale A) = ∏ i, R.base.σ i := by
  rw [Lottery.discreteScale]
  conv_rhs => rw [Fintype.prod_sum_type,Fintype.prod_sum_type]
  refine congrArg ((∏ i, R.base.σ (.inl i)) * ·)
    (congrArg ((∏ i, R.base.σ (.inr (.inl i))) * ·) ?_)
  exact prod_congr rfl fun i _ => R.scale_eq call i

lemma volume : |R.base.M.det| =
    (A).μ⁻¹ * ((∏ i, (R.lottery call).size i) * Lottery.discreteScale A) := by
  rw [R.prod_eq]
  change _ = (Packing.volumeFactor _ _)⁻¹ * _
  have hp : 0 < ∏ i, R.base.σ i := prod_pos fun i _ => R.base.positive i
  rw [Packing.volumeFactor,mul_inv,inv_inv,mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

lemma sheets_eq : R.base.code.sheet = (R.lottery call).rowsFor := by
  funext i
  rcases i with i|i|i|i
  · change R.base.code.sheet (.inl i) = R.deck (i.natAdd r)
    rw [deck,Fin.append_right]
  · rfl
  · rfl
  · rfl

def data : Presentation.CoordinateData (R.layout call) where
  large := R.lottery call
  equiv := by
    have he : Sum.elim (R.presentation call).loc (R.lottery call).loc =
        (finSumFinEquiv (m:=r) (n:=k) : Fin r ⊕ Fin k → Fin (r+k)) := by
      funext i
      cases i with
      | inl j => exact (finSumFinEquiv_apply_left j).symm
      | inr j => exact (finSumFinEquiv_apply_right j).symm
    rw [he]
    exact finSumFinEquiv.bijective
  continuous i := by
    change R.kind (i.castAdd k) = none
    rw [kind,Fin.append_left]
  discrete i := by
    change R.kind (i.natAdd r) = some (R.base.σ (.inl i))
    rw [kind,Fin.append_right]
  weights := rfl
  draws := rfl
  sheets := R.sheets_eq call
  volume := R.volume call

lemma digit_scale (i : XX) : (R.data call).digitScale i = R.base.σ i := by
  rcases i with i|i|i
  · rfl
  · rfl
  exact R.scale_eq call i

end Classified
end DL
end FourTerm
