module

public import FourTermBound.DVLargeWords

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
attribute [local irreducible] thresholdLarge wideCase

def bigProb (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (Y : ℝ)
    (X : Table A.total j) (z : Pos j → ℤ) :=
  ∑ a ∈ bigPool (A:=A) D i Y,
    bigWeight (A:=A) D i Y a * (if (quadratics X).mulVec a = z then 1 else 0)

theorem big_event (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (Y : ℝ)
    (x : LongTable A j) (y : ActualTable A j) (z : Pos j → ℤ) :
    Y ^ Fintype.card (Pos j) * bigProb (A:=A) D i Y (combine x y) z =
      largeMass i D Y x y z := by
  rw [largeMass,bigProb]
  split
  next hh =>
    simp only [bigPool,bigWeight,hh,ite_true,mul_ite,mul_one,mul_zero]
    exact (allRow (A:=A) D i).price_event _ _ _
  next hh =>
    rw [short_sum D i Y hh]
    simp only [extend_image,kept,mul_ite,mul_one,mul_zero]
    exact (pureRow (A:=A) D i).price_event _ _ _

end LiftLaw
end DN
end FourTerm
