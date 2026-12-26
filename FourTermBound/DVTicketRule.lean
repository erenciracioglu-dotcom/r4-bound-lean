module

public import FourTermBound.DVLottery
public import FourTermBound.DVJointRule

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}



open CoeffRow

open FiberSum.Split.Whole
open scoped ENNReal
variable {β : Type} [Fintype β]

namespace Lottery
variable (L : Lottery A β)

attribute [local irreducible] thresholdLarge wideCase
def rule (call : Call p C δ w t I f U) (D : Products p A.a (DS.rest p A.a)) :
    Rule (Tickets A β) where
  nodes := Fintype.piFinset (fun i => bigPool (A:=A) D (L.loc i) (L.size i))
  weight s := ∏ i, bigWeight (A:=A) D (L.loc i) (L.size i) (s i)
  pos s _ := prod_nonneg fun i _ => bigWeight_nn call (L.loc i) (L.lower i) (s i)
  total := by
    rw [← prod_univ_sum (fun i => bigPool (A:=A) D (L.loc i) (L.size i))
      (fun i => bigWeight (A:=A) D (L.loc i) (L.size i))]
    simp only [fun i => bigWeight_total (A:=A) (D:=D) call (L.loc i) (L.lower i),prod_const_one,le_refl]

lemma rule_weight (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :
    ENNReal.ofReal ((L.rule call D).chargeAt s) = L.weight D s := by
  rw [Rule.chargeAt,weight,independent]
  split
  next h =>
    rw [ite_eq_left (show s ∈ Fintype.piFinset (fun i =>
      bigPool (A:=A) D (L.loc i) (L.size i)) from h)]
    rfl
  next h =>
    rw [ite_eq_right (show s ∉ Fintype.piFinset (fun i =>
      bigPool (A:=A) D (L.loc i) (L.size i)) from h),ENNReal.ofReal_zero]

end Lottery
end LiftLaw
end DN
end FourTerm
