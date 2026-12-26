module

public import FourTermBound.DVDOStart
public import FourTermBound.DVCubeBlocks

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
open Cubes Cubes.Count
variable (H : LiftLaw A) (call : Call p C δ w t I f U) {j : ℕ}
  {X : Cubes.Data A.total j}
variable {g : Face j → Pt I.n → ℂ} {V : Progressions A.total}
  {D : Products p A.a (DS.rest p A.a)}

abbrev LongTable (A : Chart p w U) (j : ℕ) := Table A.longs j
abbrev ActualTable (A : Chart p w U) (j : ℕ) := Table A.actual j

def combine (x : LongTable A j) (y : ActualTable A j) : Table A.total j := Fin.append x y

lemma same_extra (x : LongTable A j) (y z : ActualTable A j) (i : Fin 32) :
    combine x y (A.extra i) = combine x z (A.extra i) := by
  let k : Fin A.longs := Fin.castAdd (DS.rest p A.a) (Fin.natAdd I.n i)
  change Fin.append x y (Fin.castAdd A.actual k) = Fin.append x z (Fin.castAdd A.actual k)
  rw [Fin.append_left,Fin.append_left]

lemma same_pair (x : LongTable A j) (y z : ActualTable A j) (i : Fin (DS.rest p A.a)) :
    combine x y (A.paired i) = combine x z (A.paired i) := by
  let k : Fin A.longs := Fin.natAdd (I.n+32) i
  change Fin.append x y (Fin.castAdd A.actual k) = Fin.append x z (Fin.castAdd A.actual k)
  rw [Fin.append_left,Fin.append_left]

lemma same_pivot (hj : j ≤ 3) (D : Products p A.a (DS.rest p A.a))
    (x : LongTable A j) (y z : ActualTable A j) :
    (A.layout D hj).trial (combine x y) = (A.layout D hj).trial (combine x z) := by
  funext i k
  exact congrFun (same_extra x y z k) i

lemma same_output (hj : j ≤ 3) (D : Products p A.a (DS.rest p A.a))
    (x : LongTable A j) (y z : ActualTable A j) (r : Fin A.a) :
    scaled ((A.layout D hj).pairs r) (combine x y) (T p) =
      scaled ((A.layout D hj).pairs r) (combine x z) (T p) := by
  have he (k) : combine x y ((A.layout D hj).pairs r k) = combine x z ((A.layout D hj).pairs r k) := by
    rcases k with ⟨t,_|_⟩ <;> exact same_pair x y z _
  have hm : squareMatrix ((A.layout D hj).pairs r) (combine x y) =
      squareMatrix ((A.layout D hj).pairs r) (combine x z) := by
    ext i c
    rcases pos_cases c with rfl|⟨t,rfl⟩
    · rfl
    rw [square_moving,square_moving,he,he]
  rw [scaled,scaled,hm]

def passes (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3) (b : ℝ) (x : LongTable A j) :=
  (A.layout D hj).Good hj b (combine x 0)

lemma good_iff (hj : j ≤ 3) (D : Products p A.a (DS.rest p A.a))
    (b : ℝ) (x : LongTable A j) (y : ActualTable A j) :
    (A.layout D hj).Good hj b (combine x y) ↔ passes D hj b x := by
  simp only [passes,Layout.Good,same_pivot hj D x y 0,same_output hj D x y 0]

def longer (V : Progressions A.total) : Progressions A.longs :=
  Cubes.Count.head (n:=A.longs) (m:=A.actual) V
def actual (V : Progressions A.total) : Progressions A.actual :=
  Cubes.Count.tail (n:=A.longs) (m:=A.actual) V

lemma valid {x : LongTable A j} {y : ActualTable A j}
    (hx : x ∈ cubes j (longer (A:=A) V)) (hy : y ∈ cubes j (actual (A:=A) V)) :
    combine x y ∈ cubes j V :=
  (append_mem V x y).mpr ⟨hx,hy⟩

theorem fix_long (V : Progressions A.total) (F : Table A.total j → ℂ) :
    cavg (cubes j V) F = cavg (cubes j (longer (A:=A) V)) (fun x =>
      cavg (cubes j (actual (A:=A) V)) fun y => F (combine x y)) :=
  Cubes.Count.split (n:=A.longs) (m:=A.actual) V F

end LiftLaw
end DN
end FourTerm
