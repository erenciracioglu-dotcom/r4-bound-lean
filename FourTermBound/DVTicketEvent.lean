module

public import FourTermBound.DVLottery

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

def checks (X : Table A.total j) (Z : Table I.n j) (s : Tickets A β) :=
  ∀ a, (quadratics X).mulVec (fun m => words A s m a) = integerWord A (L.rowsFor a) Z

def fixedTests (A : Chart p w U) (y : ActualTable A j) (Z : Table I.n j) :=
  (∀ o, integerWord A (A.O o) Z = 0) ∧ (∀ i, actualResult A y i = observed A Z i)

variable (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j)

omit [Fintype β] in
theorem split_tests (s : Tickets A β) :
    L.checks (combine x y) Z s ↔ L.test (combine x y) Z s ∧ fixedTests A y Z := by
  have h (i) : integerWord A (dual A i) Z = observed A Z i := (observation Z i).symm
  simp only [checks,Sheets,Sum.forall,words,rowsFor,Sum.elim_inl,Sum.elim_inr,
    show (fun _ : Mono A.total => (0:ℤ)) = 0 from rfl,mulVec_zero,actual_image,h]
  simp only [test,fixedTests,Sum.forall,eq_comm (a:=(0 : Pos j → ℤ))]

def discreteScale (A : Chart p w U) :=
  (∏ o, A.N o) * (∏ i, scale A i)

lemma fixed_scale :
    (if fixedTests A y Z then discreteScale A ^ Fintype.card (Pos j) else 0) =
      (∏ o, omittedMass A Z o) * ‖outputAtoms A (observed A Z) y‖ := by
  simp only [omittedMass,actual_factor,fixedTests,discreteScale,mul_pow,← prod_pow]
  rw [product_test (fun o => integerWord A (A.O o) Z = 0)
    (fun o => A.N o ^ Fintype.card (Pos j)),
    product_test (fun i => actualResult A y i = observed A Z i)
      (fun i => scale A i ^ Fintype.card (Pos j))]
  split_ifs <;> simp_all only [and_self,mul_zero,zero_mul] <;> tauto

include call in
theorem check_mass (D : Products p A.a (DS.rest p A.a)) :
    (weighted (L.weight D) (L.checks (combine x y) Z)).toReal =
      if fixedTests A y Z then L.prob D (combine x y) Z else 0 := by
  have he : L.checks (combine x y) Z =
      fun s => L.test (combine x y) Z s ∧ fixedTests A y Z :=
    funext fun s => propext (L.split_tests x y Z s)
  rw [he]
  by_cases h : fixedTests A y Z
  · simp only [h,and_true,ite_true,L.tested call, ENNReal.toReal_ofReal (L.prob_nn call _ _ _)]
  simp [h,weighted]

theorem rescale (D : Products p A.a (DS.rest p A.a)) (q : ℝ)
    (hq : q = if fixedTests A y Z then L.prob D (combine x y) Z else 0) :
    ((∏ i, L.size i) * discreteScale A) ^ Fintype.card (Pos j) * q =
      (∏ i, largeMass (L.loc i) D (L.size i) x y (integerWord A (A.deck (L.loc i)) Z)) *
        ((∏ o, omittedMass A Z o) * ‖outputAtoms A (observed A Z) y‖) := by
  rw [← fixed_scale,← L.scaled Z D x y,hq,mul_pow]
  split <;> ring

end Lottery
end LiftLaw
end DN
end FourTerm
