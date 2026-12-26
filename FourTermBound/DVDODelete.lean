module

public import FourTermBound.DVDORegular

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

lemma pivot_fix (hj : j ≤ 3) (x : LongTable A j) (y : ActualTable A j) (i : Fin I.n) :
    Split.core (A.pivotSlots hj) (affine (combine x y)) (A.mesh i) (I.H i) =
    Split.core (A.pivotSlots hj) (affine (combine x 0)) (A.mesh i) (I.H i) := by
  have he : left (A.pivotSlots hj) (affine (combine x y)) =
      left (A.pivotSlots hj) (affine (combine x 0)) := by
    ext r (_|k)
    · rfl
    exact congrFun (same_extra x y 0 (Layout.minor hj k)) r
  rw [Split.core,Split.core,he]

lemma frozen_columns (hx : In (rows (combine x y)) A.box.sites)
    (i : Fin I.n) (r : Var j) (k : Var A.total) :
    |FiberSum.rescale (affine (combine x y)) (A.mesh i) (I.H i) r k -
      FiberSum.rescale (affine (combine x 0)) (A.mesh i) (I.H i) r k| ≤ sigma p := by
  have hs : 0 ≤ sigma p := (exp_pos _).le
  cases k with
  | none =>
    have he : affine (combine x y) r none = affine (combine x 0) r none := rfl
    simpa only [FiberSum.rescale,of_apply,he,sub_self,abs_zero] using hs
  | some k =>
    unfold Chart.total at k
    cases k using Fin.addCases with
    | left k =>
      simpa only [FiberSum.rescale,affine,of_apply,hom,rows,combine,Fin.append_left,
        sub_self,abs_zero] using hs
    | right k =>
      have he : FiberSum.rescale (affine (combine x 0)) (A.mesh i) (I.H i) r
          (some (Fin.natAdd A.longs k)) = 0 := by
        simp [FiberSum.rescale,affine,hom,rows,combine,Fin.append_right]
      rw [he,sub_zero]
      apply (A.all_entries hx i r _).trans
      change A.radius (some (A.short k)) ≤ _
      rw [Chart.radius,A.short_idx,Chart.longs,ite_eq_right (by omega)]

def rowDensity (hj : j ≤ 3) (x : LongTable A j) (i : Fin I.n) :=
  solution (A.pivotSlots hj) (A.mesh i) (A.rowWeights i)
    (Split.core (A.pivotSlots hj) (affine (combine x 0)) (A.mesh i) (I.H i))
    (flank (A.pivotSlots hj) (affine (combine x 0)) (A.mesh i) (I.H i))

def rowProb (X : Table A.total j) (i : Fin I.n) (z : Col j) :=
  Split.event (affine X) (A.mesh i) (A.rowWeights i) z

include call in
theorem row_estimate (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (i : Fin I.n) (z : Col j) :
    ∃ ε : ℝ, |ε| ≤ exp ((83+12*Fintype.card (Var A.total))*(2*b^11))*sigma p ∧
      (I.H i:ℝ)^Fintype.card (Var j) * rowProb (combine x y) i z =
        if z ∈ (linear (rows (combine x y))).range then
          (linear (rows (combine x y))).range.index * (rowDensity hj x i (FiberSum.target (I.H i) z)+ε)
        else 0 := by
  have hr := A.prepared call hb hx ((good_iff hj D b x y).mpr h) i
  have he := hr.compare (N:=flank (A.pivotSlots hj) (affine (combine x 0)) (A.mesh i) (I.H i))
    (fun r k => frozen_columns hx i r (incl _ k)) z
  rw [affine_range,pivot_fix] at he
  exact he

end LiftLaw
end DN
end FourTerm
