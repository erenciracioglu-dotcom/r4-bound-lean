module

public import FourTermBound.DVDRPairs
public import FourTermBound.DVDRDraw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ}

namespace Pairs
variable (D : Pairs a l m κ)

abbrev Label (a l : ℕ) :=
  {j : (Fin a → Fin l) × (Fin a → Fin l) // ∀ i, j.1 i ≠ j.2 i}

def chosen (j : Label a l) : Fin a ⊕ Fin a → Fin m :=
  Sum.elim (fun i => D.row i (j.val.2 i)) (fun i => D.row i (j.val.1 i))

lemma chosen_inj (j : Label a l) : Function.Injective (D.chosen j) := by
  rintro (i|i) (k|k) he
  · exact congrArg _ (D.rows _ _ _ _ he).1
  · obtain ⟨rfl,hj⟩ := D.rows _ _ _ _ he
    exact (j.property i hj.symm).elim
  · obtain ⟨rfl,hj⟩ := D.rows _ _ _ _ he
    exact (j.property i hj).elim
  exact congrArg _ (D.rows _ _ _ _ he).1

def select (j : Label a l) (k : Fin m) : Slots m a :=
  if h : ∃ i, D.chosen j i = k then Sum.inr (Classical.choose h) else Sum.inl k

lemma select_inj (j : Label a l) : Function.Injective (D.select j) := by
  apply Function.LeftInverse.injective (g:=Sum.elim id (D.chosen j))
  intro k
  unfold select
  split
  · next h => exact Classical.choose_spec h
  rfl

def slots (j : Label a l) : Fin m ↪ Slots m a := ⟨D.select j,D.select_inj j⟩

lemma take_chosen (j : Label a l) (i : Fin a ⊕ Fin a) :
    D.slots j (D.chosen j i) = Sum.inr i := by
  change D.select j _ = _
  have he : ∃ k, D.chosen j k = D.chosen j i := ⟨i,rfl⟩
  rw [select,dite_eq_left he,D.chosen_inj j (Classical.choose_spec he)]

lemma leave_slot (j : Label a l) (k : Fin m) (h : ∀ i, D.chosen j i ≠ k) :
    D.slots j k = Sum.inl k := by
  change D.select j k = _
  exact dite_eq_right (not_exists.mpr h)

lemma col_slot (j : Label a l) (i : Fin a) (k : Fin l) :
    D.slots j (D.col i k) = Sum.inl (D.col i k) := by
  apply D.leave_slot
  rintro (r|r) <;> exact D.disjoint _ _ _ _

end Pairs
end DR
end FourTerm
