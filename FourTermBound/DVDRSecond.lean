module

public import FourTermBound.DVDRFirst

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

variable {α ι : Type} [MeasurableSpace α]

def mainIndex (hl : 2 ≤ l) (w : Vec l) := first hl (fun j => |w j|)

def mask (hl : 2 ≤ l) (w : Vec l) : Vec l := fun j =>
  if mainIndex hl w = j then -1 else |w j|

def nextIndex (hl : 2 ≤ l) (w : Vec l) := first hl (mask hl w)

lemma main_le (hl : 2 ≤ l) (w : Vec l) (j : Fin l) :
    |w j| ≤ |w (mainIndex hl w)| := first_ge hl (fun k => |w k|) j

lemma index_ne (hl : 2 ≤ l) (w : Vec l) : mainIndex hl w ≠ nextIndex hl w := by
  have h : ∃ i : Fin l, mainIndex hl w ≠ i := by
    by_cases he : mainIndex hl w = ⟨0,by omega⟩
    · exact ⟨⟨1,by omega⟩,by rw [he]; simp⟩
    exact ⟨_,he⟩
  obtain ⟨i,hi⟩ := h
  intro he
  have h₁ : mask hl w i ≤ mask hl w (nextIndex hl w) := first_ge hl _ _
  rw [mask,ite_eq_right hi,mask,ite_eq_left he] at h₁
  linarith only [h₁,abs_nonneg (w i)]

lemma next_le (hl : 2 ≤ l) (w : Vec l) (j : Fin l) (hj : j ≠ mainIndex hl w) :
    |w j| ≤ |w (nextIndex hl w)| := by
  have h₁ : mask hl w j ≤ mask hl w (nextIndex hl w) := first_ge hl _ _
  rwa [mask,ite_eq_right (Ne.symm hj),mask,ite_eq_right (index_ne _ _)] at h₁

lemma main_classes (hl : 2 ≤ l) : Classes (mainIndex hl) := by
  apply (first_classes hl).comp (f:=fun w : Vec l => fun j => |w j|)
  exact (show Continuous (fun w : Vec l => fun j => |w j|) by fun_prop).measurable

lemma next_classes (hl : 2 ≤ l) : Classes (nextIndex hl) := by
  apply (first_classes hl).comp (f:=mask hl)
  apply Measurable.of_eval
  intro i
  exact Measurable.ite (main_classes hl i) measurable_const
    (show Continuous fun w : Vec l => |w i| by fun_prop).measurable

end DR
end FourTerm
