module

public import FourTermBound.DVReservedPairs
public import FourTermBound.DVDeckMixedEntry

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

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole

open CoeffRow
attribute [local irreducible] thresholdLarge wideCase
variable (hD : D.Clear) (i : Fin A.a) (a₀ : Fin (rank p)) (b₀ : Fin (width p))

include call
include hD

lemma near_unused (s : Fin (realPairs p)) (k : Bool) :
    A.near (free_bounds call).1 a₀ ≠ (pureRow (A:=A) D i).pair s k := by
  intro he
  have hm := congrArg Fin.val he
  rw [Chart.near_index] at hm
  change I.n+32+a₀.val = I.n+32+(atLabel (A:=A) D i s k).val at hm
  have ht : freeCols p ≤ (atLabel (A:=A) D i s k).val := by
    cases k
    · exact (hD i s).1
    exact (hD i s).2
  have hu := (free_bounds call).1
  unfold width at hu
  omega

lemma small_plain :
    ¬ (pureRow (A:=A) D i).prominent (smallPair call A a₀ b₀) := by
  rintro (he|⟨k,he⟩)
  · rcases mon_eq he with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
  rcases mon_eq he with ⟨h,_⟩|⟨h,_⟩
  · exact near_unused call hD i a₀ k false (Option.some.inj h)
  exact near_unused call hD i a₀ k true (Option.some.inj h)

lemma cross_plain :
    ¬ (allRow (A:=A) D i).prominent (crossPair call A a₀ b₀) := by
  rintro (he|⟨k,he⟩)
  · rcases mon_eq he with ⟨h,_⟩|⟨h,_⟩ <;> contradiction
  rcases mon_eq he with ⟨h,_⟩|⟨h,_⟩
  · exact near_unused call hD i a₀ k false (keep_inj A (Option.some.inj h))
  exact near_unused call hD i a₀ k true (keep_inj A (Option.some.inj h))

def depth (p : ℕ) (Y : ℝ) := sigma p*Y/(T p:ℝ)^2

lemma small_depth (Y : ℝ) :
    (pureRow (A:=A) D i).unit Y (smallPair call A a₀ b₀) = depth p Y := by
  rw [CoeffRow.unit,amount,ite_eq_right (small_plain call hD i a₀ b₀),smallPair,length_mon,depth,
    mul_comm Y,sq]
  rfl

lemma cross_depth (Y : ℝ) :
    (allRow (A:=A) D i).unit Y (crossPair call A a₀ b₀) = depth p Y := by
  rw [CoeffRow.unit,amount,ite_eq_right (cross_plain call hD i a₀ b₀),crossPair,length_mon,depth,
    mul_comm Y,sq]
  simp only [extent,allRow,keepLong,Chart.sides_long]

end LiftLaw
end DN
end FourTerm
