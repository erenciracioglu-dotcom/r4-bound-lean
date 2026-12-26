module

public import FourTermBound.DVDRSlots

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

lemma row_slot (j : Label a l) (i : Fin a) (k : Fin l) :
    D.slots j (D.row i k) =
      if j.val.1 i = k then .inr (.inr i)
      else if j.val.2 i = k then .inr (.inl i) else .inl (D.row i k) := by
  split
  · next h =>
    subst k
    exact D.take_chosen j (.inr i)
  next h =>
    split
    · next he =>
      subst k
      exact D.take_chosen j (.inl i)
    next he =>
      apply D.leave_slot
      rintro (s|s) hs
      · obtain ⟨rfl,ht⟩ := D.rows _ _ _ _ hs
        exact he ht
      obtain ⟨rfl,ht⟩ := D.rows _ _ _ _ hs
      exact h ht

def replace (j : Label a l) (x : Vec m) (s t : Vec a) : Vec m :=
  draw (D.slots j) (x,t,s)

lemma keep_col (j : Label a l) (x : Vec m) (s t : Vec a) (i : Fin a) (k : Fin l) :
    D.replace j x s t (D.col i k) = x (D.col i k) := by
  simp [replace,draw,D.col_slot]

lemma keep_slope (j : Label a l) (x : Vec m) (s t : Vec a) :
    D.slope (D.replace j x s t) = D.slope x := by
  ext i k
  simp only [slope,D.keep_col]

lemma insert_row (j : Label a l) (x : Vec m) (s t : Vec a) (i : Fin a) (k : Fin l) :
    D.replace j x s t (D.row i k) = D.replace j x 0 0 (D.row i k) +
      (if j.val.1 i = k then s i else 0) + (if j.val.2 i = k then t i else 0) := by
  simp only [replace,draw,D.row_slot]
  by_cases h : j.val.1 i = k
  · subst k
    simp [(j.property i).symm]
  by_cases hh : j.val.2 i = k <;> simp [h,hh]

end Pairs
end DR
end FourTerm
