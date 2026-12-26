module

public import FourTermBound.DVLargeEvent
public import FourTermBound.DVWordProduct
public import FourTermBound.DVActualWords
public import FourTermBound.DVOmittedWeight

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

abbrev Tickets (A : Chart p w U) (β : Type) := β → Word A.total
abbrev Sheets (A : Chart p w U) (β : Type) := β ⊕ Fin A.o ⊕ Axis A

structure Lottery (A : Chart p w U) (β : Type) where
  loc : β → Fin A.a
  size : β → ℝ
  lower : ∀ i, (T p:ℝ)^1000 ≤ size i

namespace Lottery
variable (L : Lottery A β)

def weight (D : Products p A.a (DS.rest p A.a)) : Tickets A β → ℝ≥0∞ :=
  independent (fun i => bigPool (A:=A) D (L.loc i) (L.size i))
    (fun i => bigWeight (A:=A) D (L.loc i) (L.size i))

def words (A : Chart p w U) (s : Tickets A β) (m : Mono A.total) : Sheets A β → ℤ :=
  Sum.elim (fun i => s i m) (Sum.elim (fun _ => 0) (fun i => actualInput A i m))

def rowsFor : Sheets A β → Pt d :=
  Sum.elim (fun i => A.deck (L.loc i)) (Sum.elim A.O (dual A))

include call in
theorem weight_total (D : Products p A.a (DS.rest p A.a)) :
    ∑' s, L.weight D s = 1 :=
  independent_total (fun i => bigWeight_nn call (L.loc i) (L.lower i))
    fun i => bigWeight_total call (L.loc i) (L.lower i)

variable (Z : Table I.n j)

def test (X : Table A.total j) (Z : Table I.n j) (s : Tickets A β) :=
  ∀ i, (quadratics X).mulVec (s i) = integerWord A (A.deck (L.loc i)) Z

def prob (D : Products p A.a (DS.rest p A.a)) (X : Table A.total j) (Z : Table I.n j) :=
  ∏ i, bigProb (A:=A) D (L.loc i) (L.size i) X (integerWord A (A.deck (L.loc i)) Z)

include call in
theorem tested (D : Products p A.a (DS.rest p A.a)) (X : Table A.total j) :
    weighted (L.weight D) (L.test X Z) = ENNReal.ofReal (L.prob D X Z) := by
  unfold weight test prob bigProb
  exact total_test (pool:=fun i => bigPool (A:=A) D (L.loc i) (L.size i))
    (price:=fun i => bigWeight (A:=A) D (L.loc i) (L.size i))
    (fun i => bigWeight_nn call (D:=D) (L.loc i) (L.lower i))
    (fun i v => (quadratics X).mulVec v = integerWord A (A.deck (L.loc i)) Z)

include call in
theorem prob_nn (D : Products p A.a (DS.rest p A.a)) (X : Table A.total j) :
    0 ≤ L.prob D X Z :=
  prod_nonneg fun i _ => sum_nonneg fun v _ =>
    mul_nonneg (bigWeight_nn call (L.loc i) (L.lower i) v) (by split <;> simp)

theorem scaled (D : Products p A.a (DS.rest p A.a)) (x : LongTable A j) (y : ActualTable A j) :
    (∏ i, L.size i)^Fintype.card (Pos j) * L.prob D (combine x y) Z =
      ∏ i, largeMass (L.loc i) D (L.size i) x y (integerWord A (A.deck (L.loc i)) Z) := by
  rw [prob,← prod_pow,← prod_mul_distrib]
  exact prod_congr rfl fun i _ => big_event D (L.loc i) (L.size i) x y _

end Lottery
end LiftLaw
end DN
end FourTerm
