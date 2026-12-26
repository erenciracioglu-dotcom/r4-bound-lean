module

public import FourTermBound.DVSegmentMod
public import FourTermBound.DVSegmentSheets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

lemma price_formula :
    avg J.smallPart.support (fun u => avg J.large.support fun v => price A x u v) =
    A.small.R.loads J.smallPart (DJ.squares A.small.N) (linear A.small.H (LiftLaw.height A x)) *
    A.large.R.loads J.large (DJ.squares A.large.N) (linear A.large.H (LiftLaw.height A x)) := by
  rw [Blocks.loads,Blocks.observe,Blocks.loads,Blocks.observe,mul_assoc,
    ← avg.mul_right,← avg.mul]
  apply avg.congr
  intro u _
  rw [← avg.mul,← avg.mul,← avg.mul]
  apply avg.congr
  intro v _
  unfold price
  split_ifs <;> simp

include call in
lemma total_price :
    avg J.smallPart.support (fun u => avg J.large.support fun v => price A x u v) ≤
    exp (b^3) * exp (b^3) := by
  rw [price_formula]
  have hn := A.count
  have hd := call.capacity.trans J.room
  apply mul_le_mul _ _ _ (exp_pos _).le
  · exact J.sheet_mass A.small (fun j => Fin.natAdd A.longs (Fin.natAdd A.large.n j))
      A.sides_small ((Nat.cast_le.mpr (by omega : A.small.a ≤ d)).trans hd) _
  · exact J.sheet_mass A.large (fun j => Fin.natAdd A.longs (Fin.castAdd A.small.n j))
      A.sides_large ((Nat.cast_le.mpr (by omega : A.large.a ≤ d)).trans hd) _
  exact Blocks.observe_nonneg (fun i => pow_pos ((exp_pos _).trans_le (A.large.size i)) _)
    (fun _ _ => zero_le_one)

include call hg in
lemma labels_cap : |J.labelsAt R x| ≤ exp (b^3)*exp (b^3)*exp (b^12) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (J.total_price call x) (exp_pos _).le)
  rw [← avg.mul_right]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro u _
  rw [← avg.mul_right]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro v _
  have hn := price_nonneg x u v
  rw [abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (J.modular_cap R call hg x u v) hn

end Segment
end DN
end FourTerm
