module

public import FourTermBound.DVTrackedOutput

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
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]


lemma ordered_sum (g : Mono n → ℤ) :
    ∑ m, g m = g (mon none none) + (∑ i, g (mon none (some i))) +
    ∑ i : Fin n, ∑ j : Fin n, if i ≤ j then g (mon (some i) (some j)) else 0 := by
  let u := fun s t : Var n => if num s ≤ num t then g (mon s t) else 0
  have ht : ∑ m, g m = ∑ s, ∑ t, u s t := by
    rw [← Fintype.sum_prod_type' u]
    apply Fintype.sum_of_injective (fun m : Mono n => m.val) Subtype.val_injective
    · intro z hz
      exact ite_eq_right (fun h => hz ⟨⟨z,h⟩,rfl⟩)
    intro m
    rw [show u m.val.1 m.val.2 = g (mon m.val.1 m.val.2) from ite_eq_left m.property,mon_restore]
  rw [ht,Fintype.sum_option,Fintype.sum_option]
  simp only [Fintype.sum_option,u,num,Nat.zero_le,↓reduceIte,show ∀ z : ℕ, ¬ z+1 ≤ 0 from fun _ => by omega,
    Nat.add_le_add_iff_right,zero_add,Fin.le_def]

lemma number_sum (A : Chart p w U) (g : Fin A.total → ℤ) :
    ∑ j, g (A.number j) = ∑ j, g j :=
  reindex_sum (m:=A.longs) (s:=A.small.n) (n:=A.large.n) g

lemma entry_read (A : Chart p w U) (L : A.Coeff) (i : Fin A.a) (s t : Var A.total) :
    readRow (A.deck i) (nearestAt A L (mon s t)) = A.sheetEntry L i s t := by
  rw [nearest_mon]
  rfl

theorem deck_at (A : Chart p w U) (L : A.Coeff) (z : Pt A.total) (i : Fin A.a) :
    (A.deckPoly L i).eval (z ∘ A.number) =
    ∑ m, atMono (A.homogeneous z) m * readRow (A.deck i) (nearestAt A L m) := by
  rw [ordered_sum]
  simp only [Chart.deckPoly,DQ.Quadric.eval,DQ.Line.eval,Function.comp_apply,
    at_mon,entry_read,Chart.homogeneous,one_mul]
  rw [number_sum A (fun j => A.sheetEntry L i none j*z j)]
  have hs (j : Fin A.total) : (∑ t,
      (if j ≤ A.number t then A.sheetEntry L i j (A.number t) else 0) * z j * z (A.number t)) =
      ∑ k, (if j ≤ k then A.sheetEntry L i j k else 0)*z j*z k :=
    number_sum A (fun k => (if j ≤ k then A.sheetEntry L i j k else 0)*z j*z k)
  simp_rw [hs]
  rw [number_sum A (fun j => ∑ k, (if j ≤ k then A.sheetEntry L i j k else 0)*z j*z k)]
  congr 1
  · exact congrArg (_ + ·) (sum_congr rfl fun _ _ => mul_comm _ _)
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  split <;> ring

end LiftLaw
end DN
end FourTerm
