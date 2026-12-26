module

public import FourTermBound.DVQuadraticReal
public import FourTermBound.DVDOEntry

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
  {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}


variable (D : Products p A.a (DS.rest p A.a)) (r : Fin A.a)

def atLabel (s : Fin (realPairs p)) : Bool → Fin (DS.rest p A.a)
  | false => D.row r s
  | true => D.col r s

def allRow : CoeffRow p A.total where
  side := A.sides
  positive := A.side_pos
  pair s k := A.paired (atLabel (A:=A) D r s k)
  lengths _ _ := A.paired_side _

def pureRow : CoeffRow p A.longs where
  side _ := T p
  positive _ := Nat.cast_pos (α:=ℝ) |>.mp (time_pos _)
  pair s k := Fin.natAdd (I.n+32) (atLabel (A:=A) D r s k)
  lengths _ _ := rfl

def longPair (hj : j ≤ 3) (v : Moving j × Bool) : Fin A.longs :=
  (pureRow (A:=A) D r).pair (Chart.assign hj (Chart.six A.big) v.1) v.2

lemma long_at (hj : j ≤ 3) (v : Moving j × Bool) :
    Fin.castAdd A.actual (longPair (A:=A) D r hj v) = A.pairedAt D hj r v := by
  rcases v with ⟨s,_|_⟩ <;> rfl

lemma long_inj (hj : j ≤ 3) : Function.Injective (longPair (A:=A) D r hj) := by
  intro v w h
  apply A.pairedAt_inj D hj r
  rw [← long_at,← long_at,h]

lemma pair_here (hj : j ≤ 3) :
    (allRow (A:=A) D r).Chosen (A.pairedAt D hj r) := by
  intro t
  refine ⟨Chart.assign hj (Chart.six A.big) t,?_⟩
  intro k
  cases k <;> rfl

lemma pure_here (hj : j ≤ 3) :
    (pureRow (A:=A) D r).Chosen (longPair (A:=A) D r hj) := by
  intro t
  exact ⟨Chart.assign hj (Chart.six A.big) t,fun _ => rfl⟩

lemma same_chosen (x : LongTable A j) (y z : ActualTable A j) :
    (allRow (A:=A) D r).Fixed (combine x y) (combine x z) :=
  fun _ _ => same_pair x y z _

lemma pure_matrix (x : LongTable A j) (y : ActualTable A j) (hj : j ≤ 3) :
    Cubes.Count.scaled (longPair (A:=A) D r hj) x (T p) =
      Cubes.Count.scaled (A.pairedAt D hj r) (combine x y) (T p) := by
  have hv (k) : x (longPair (A:=A) D r hj k) = combine x y (A.pairedAt D hj r k) := by
    rw [← long_at,combine,Fin.append_left]
  have he : squareMatrix (longPair (A:=A) D r hj) x = squareMatrix (A.pairedAt D hj r) (combine x y) := by
    ext i u
    rcases pos_cases u with rfl|⟨t,rfl⟩
    · rfl
    rw [square_moving,square_moving,hv,hv]
  rw [Cubes.Count.scaled,Cubes.Count.scaled,he]

end LiftLaw
end DN
end FourTerm
