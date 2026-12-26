module

public import FourTermBound.DVDRRows
public import FourTermBound.DVDRSecond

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

def positions (hl : 2 ≤ l) (x : Vec m) : Label a l :=
  ⟨(fun i => mainIndex hl (D.slope x i),fun i => nextIndex hl (D.slope x i)),
    fun i => index_ne hl (D.slope x i)⟩

lemma positions_classes : Classes (D.positions hl) := by
  have hm (i : Fin a) : Measurable (fun x => D.slope x i) :=
    Measurable.of_eval fun k => (D.slope_cont i k).measurable
  have h₁ : Classes (fun x => (D.positions hl x).val.1) :=
    classes_vec fun i => (main_classes hl).comp (hm i)
  have h₂ : Classes (fun x => (D.positions hl x).val.2) :=
    classes_vec fun i => (next_classes hl).comp (hm i)
  intro j
  have he : {x | D.positions hl x = j} = {x | (D.positions hl x).val.1 = j.val.1} ∩
      {x | (D.positions hl x).val.2 = j.val.2} := by
    ext x
    change D.positions hl x = j ↔ (D.positions hl x).val.1 = j.val.1 ∧
      (D.positions hl x).val.2 = j.val.2
    exact ⟨fun h => by rw [h]; exact ⟨rfl,rfl⟩,fun h => Subtype.ext (Prod.ext h.1 h.2)⟩
  rw [he]
  exact (h₁ _).inter (h₂ _)

lemma stable (j : Label a l) (x : Pool m a) :
    D.positions hl (draw (D.slots j) x) = D.positions hl x.1 := by
  change D.positions hl (D.replace j x.1 x.2.2 x.2.1) = _
  simp only [positions,D.keep_slope]

lemma fresh_cont (j : Label a l) : Continuous (fun w : Pool m a =>
    D.replace j w.1 w.2.1 w.2.2) := by
  apply continuous_pi
  intro k
  simp only [replace,draw]
  cases D.slots j k with
  | inl i => exact (continuous_apply i).comp continuous_fst
  | inr r =>
    cases r with
    | inl i => exact (continuous_apply i).comp continuous_snd.snd
    | inr i => exact (continuous_apply i).comp continuous_snd.fst

end Pairs
end DR
end FourTerm
