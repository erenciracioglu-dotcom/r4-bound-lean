module

public import FourTermBound.DVReducedChart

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


variable [Fintype χ]
namespace Reduced
variable (R : Reduced p w W r χ)
local notation "v" => chartWidth (B p) w


def colR (i : Fin r) := v⁻¹ • R.axes.embed (basisVector i)
def colS (i : χ) := (R.σ i / v) • R.code.extra (basisVector i)
def rowR (i : Fin r) (j : Fin d) := R.axes.coords (v • basisVector j) i
def rowS (i : χ) (j : Fin d) := -(v * (R.code.sheet i j:ℝ)) / R.σ i

lemma evalR (i : Fin r) (x : Vec d) :
    ∑ j, R.rowR i j * x j = R.axes.coords (v • x) i := by
  have hx : v • x = ∑ j, x j • (v • basisVector j) := by
    funext j
    simp [Finset.sum_apply,Pi.smul_apply,basisVector,mul_comm]
  rw [hx,map_sum,Finset.sum_apply]
  exact sum_congr rfl fun j _ => by rw [map_smul,Pi.smul_apply,smul_eq_mul,mul_comm];rfl

lemma evalS (i : χ) (x : Vec d) :
    ∑ j, R.rowS i j * x j = DN.coordinate v (R.code.sheet i) (R.σ i) x := by
  simp only [rowS,DN.coordinate,rowValue,mul_sum,← sum_neg_distrib,Finset.sum_div]
  exact sum_congr rfl fun j _ => by ring

lemma evalRR (i j : Fin r) :
    ∑ s, R.rowR j s * R.colR i s = if i=j then 1 else 0 := by
  rw [R.evalR,colR,smul_inv_smul₀ R.pos.ne',R.axes.left,basisVector]
  simp [eq_comm]

lemma evalRS (i : χ) (j : Fin r) :
    ∑ s, R.rowR j s * R.colS i s = 0 := by
  rw [R.evalR,colS,map_smul,map_smul,R.horizontal,smul_zero,smul_zero,Pi.zero_apply]

lemma evalSR (i : Fin r) (j : χ) :
    ∑ s, R.rowS j s * R.colR i s = 0 := by
  have hx : W.mem (R.colR i) := DT.DL.scale (R.axes.inside _) _
  rw [R.evalS,DN.coordinate,R.bound.normal _ _ hx,mul_zero,neg_zero,zero_div]

lemma evalSS (i j : χ) :
    ∑ s, R.rowS j s * R.colS i s = if i=j then 1 else 0 := by
  have ha : rowValue (R.code.sheet j) (R.colS i) =
      (R.σ i/v)*rowValue (R.code.sheet j) (R.code.extra (basisVector i)) := by
    simp only [rowValue,colS,Pi.smul_apply,smul_eq_mul,mul_sum,mul_left_comm (R.σ i/v)]
  rw [R.evalS,DN.coordinate,ha,← mul_assoc,mul_div_cancel₀ _ R.pos.ne',
    ← mul_neg,R.vertical,basisVector]
  by_cases h : i = j
  · subst j; simp [(R.positive i).ne']
  · simp [h,Ne.symm h]

end Reduced
end DL
end FourTerm
