module

public import FourTermBound.DVDRPositions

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

variable (hl : 2 ≤ l)

/-- Outside the support of the outer law, use a harmless bounded value.
The output and replacement identities are needed on the support. -/
def fill (j : Label a l) (x : Vec m) (s t : Vec a) : Vec m :=
  if UnitBox x then D.replace j x s t else 0

lemma fill_meas (j : Label a l) :
    Measurable (fun w : Pool m a => D.fill j w.1 w.2.1 w.2.2) := by
  have hx : MeasurableSet {w : Pool m a | UnitBox w.1} := by
    simp only [in_box]
    exact measurable_fst measurableSet_Icc
  exact Measurable.ite hx (D.fresh_cont j).measurable measurable_const

lemma fill_box (j : Label a l) (x : Vec m) (s t : Vec a) (hs : UnitBox s) (ht : UnitBox t) :
    UnitBox (D.fill j x s t) := by
  intro k
  rw [fill]
  split
  · next hx =>
    simp only [replace,draw]
    cases D.slots j k with
    | inl i => exact hx i
    | inr r =>
      cases r with
      | inl i => exact ht i
      | inr i => exact hs i
  exact ⟨le_rfl,zero_le_one⟩

lemma fill_close (j : Label a l) (x : Vec m) (s s' t : Vec a) (r : ℝ)
    (hr : 0 ≤ r) (he : ∀ i, |s i - s' i| ≤ r) (k : Fin m) :
    |D.fill j x s t k - D.fill j x s' t k| ≤ r := by
  unfold fill
  by_cases hx : UnitBox x
  · simp only [ite_eq_left hx,replace,draw]
    cases D.slots j k with
    | inl i => simpa using hr
    | inr u =>
      cases u with
      | inl i => simpa using hr
      | inr i => exact he i
  simpa [hx] using hr

end Pairs
end DR
end FourTerm
