module

public import FourTermBound.DVWordLaw
public import FourTermBound.DVBlockWords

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

def keepLong (A : Chart p w U) : Fin A.longs → Fin A.total := Fin.castAdd A.actual
lemma keep_inj (A : Chart p w U) : Function.Injective (keepLong A) := by
  intro i t h
  exact Fin.ext (congrArg (Fin.val (n:=A.total)) h)

lemma kept (x : LongTable A j) (y : ActualTable A j) : combine x y ∘ keepLong A = x := by
  funext i
  rw [Function.comp_apply,keepLong,combine,Fin.append_left]

def bigPool (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (Y : ℝ) :
    Finset (Word A.total) :=
  if wideCase p Y then (allRow (A:=A) D i).pool Y else
    ((pureRow (A:=A) D i).pool Y).image (extendWord (keepLong A))

def bigWeight (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (Y : ℝ) (z : Word A.total) :=
  if wideCase p Y then (allRow (A:=A) D i).price Y z else
    (pureRow (A:=A) D i).price Y (z ∘ renamed (keepLong A))

variable (i : Fin A.a) {Y : ℝ}

include call in
lemma bigWeight_nn (hY : (T p:ℝ)^1000 ≤ Y) (z : Word A.total) :
    0 ≤ bigWeight (A:=A) D i Y z := by
  rw [bigWeight]
  split
  next h =>
    exact (allRow (A:=A) D i).price_nn A.big (base_time call) (enough_wide i h.le) z
  exact (pureRow (A:=A) D i).price_nn A.big (base_time call) (pure_wide i hY) _

lemma short_sum (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (Y : ℝ)
    (hy : ¬ wideCase p Y) (F : Word A.total → ℝ) :
    ∑ z ∈ bigPool (A:=A) D i Y, bigWeight (A:=A) D i Y z * F z =
      ∑ u ∈ (pureRow (A:=A) D i).pool Y, (pureRow (A:=A) D i).price Y u *
        F (extendWord (keepLong A) u) := by
  rw [bigPool,ite_eq_right hy,sum_image (extend_inj (keep_inj A)).injOn]
  refine sum_congr rfl fun u _ => ?_
  rw [bigWeight,ite_eq_right hy,show extendWord (keepLong A) u ∘ renamed (keepLong A) = u from
    funext (extend_read (keep_inj A) u)]

include call in
lemma bigWeight_total (hY : (T p:ℝ)^1000 ≤ Y) :
    ∑ z ∈ bigPool (A:=A) D i Y, bigWeight (A:=A) D i Y z = 1 := by
  by_cases hh : wideCase p Y
  · simp only [bigPool,bigWeight,hh,ite_true]
    exact (allRow (A:=A) D i).price_total A.big (base_time call) (enough_wide i hh.le)
  have hi := short_sum (A:=A) D i Y hh (fun _ => 1)
  simp only [mul_one] at hi
  exact hi.trans ((pureRow (A:=A) D i).price_total A.big (base_time call) (pure_wide i hY))

end LiftLaw
end DN
end FourTerm
