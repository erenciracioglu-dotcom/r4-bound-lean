module

public import FourTermBound.DVDNResidueMask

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

namespace Chart
variable (A : Chart p w U)
variable {q : ℕ}

def sheetEntry (X : A.Coeff) (i : Fin A.a) (s t : A.Index) : ℤ :=
  ∑ j, A.deck i j * A.beta X s t j

def number (r : Labels A) : Fin A.total := reindex _ _ _ r

def deckPoly (X : A.Coeff) (i : Fin A.a) : DQ.Quadric (Labels A) where
  base := ⟨A.sheetEntry X i none none,fun r => A.sheetEntry X i none (A.number r)⟩
  q r t := if A.number r ≤ A.number t then
    A.sheetEntry X i (A.number r) (A.number t) else 0

lemma entry_mod {X Y : A.Coeff} (h : A.Agrees q X Y) (i : Fin A.a) (s t : A.Index) :
    (A.sheetEntry X i s t:ZMod q) = (A.sheetEntry Y i s t:ZMod q) := by
  simp only [sheetEntry,Int.cast_sum,Int.cast_mul]
  exact sum_congr rfl fun j _ => congrArg _ (h s t j)

lemma deck_mod {X Y : A.Coeff} (h : A.Agrees q X Y) (i : Fin A.a) (s t : Labels A) :
    ((A.deckPoly X i).hessian s t:ZMod q) = ((A.deckPoly Y i).hessian s t:ZMod q) := by
  simp only [DQ.Quadric.hessian,deckPoly,Int.cast_add]
  split_ifs <;> simp only [A.entry_mod h]

def mixedTable (call : Call p C δ w t I f U) (q : ℕ) (X : A.Coeff) :
    DQ.Random.Cube q A.a (rank p) (width p) :=
  fun i s t => (A.deckPoly X i).hessian (.inl (A.near (free_bounds call).1 s)) (.inl (A.far t))

lemma mixed_depends (call : Call p C δ w t I f U) (q : ℕ)
    (R : DQ.Random.Cube q A.a (rank p) (width p) → Prop) :
    A.Depends q (fun X => R (A.mixedTable call q X)) := by
  intro X Y h
  have hh : A.mixedTable call q X = A.mixedTable call q Y := by
    funext i s t
    exact A.deck_mod h i _ _
  exact iff_of_eq (congrArg R hh)

end Chart
end DN
end FourTerm
