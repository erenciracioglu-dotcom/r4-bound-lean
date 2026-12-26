module

public import FourTermBound.DVLocalInput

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

open DM
attribute [local irreducible] thresholdLarge wideCase

open FiberSum.Split.Whole
open scoped ENNReal
variable {β : Type} [Fintype β]

def paid (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a)
    (Y : ℝ) (z : Word A.total) :=
  if z ∈ bigPool (A:=A) D i Y then bigWeight (A:=A) D i Y z else 0

def scaledPaid (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a)
    (Y : ℝ) (z : Word A.total) :=
  Y^Fintype.card (Mono A.total) * paid (A:=A) D i Y z

include call in
lemma paid_nn (i : Fin A.a) {Y : ℝ} (hy : (T p:ℝ)^1000 ≤ Y) (z : Word A.total) :
    0 ≤ paid (A:=A) D i Y z := by
  unfold paid
  split
  · exact bigWeight_nn call i hy _
  exact le_rfl

namespace Lottery
variable (L : Lottery A β)

def ticketPrice (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :=
  ∏ i, paid (A:=A) D (L.loc i) (L.size i) (s i)

def normalPrice (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :=
  ∏ i, scaledPaid (A:=A) D (L.loc i) (L.size i) (s i)

theorem exact_price (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :
    L.weight D s = ENNReal.ofReal (L.ticketPrice D s) := by
  unfold ticketPrice paid weight Whole.independent
  rw [product_test (fun i => s i ∈ bigPool (A:=A) D (L.loc i) (L.size i))
    (fun i => bigWeight (A:=A) D (L.loc i) (L.size i) (s i))]
  simp only [Fintype.mem_piFinset]
  split <;> simp

include call in
theorem ticket_nn (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :
    0 ≤ L.ticketPrice D s :=
  prod_nonneg fun i _ => paid_nn call (L.loc i) (L.lower i) _

theorem scale_price (D : Products p A.a (DS.rest p A.a)) (s : Tickets A β) :
    L.normalPrice D s =
      (∏ i, L.size i)^Fintype.card (Mono A.total) * L.ticketPrice D s := by
  rw [normalPrice,ticketPrice,← prod_pow,← prod_mul_distrib]
  rfl

end Lottery
end LiftLaw
end DN
end FourTerm
