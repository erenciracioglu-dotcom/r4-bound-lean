module

public import FourTermBound.DVDRSelection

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

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

namespace Selection
variable (H : Selection V l κ)

def box (i : Fin a) (j : Fin l) (r : ℝ) : Set (Vec m) :=
  {x | ∀ k : {k : Fin l // k ≠ j}, x (H.coord i k.val) ∈
    Set.Icc (H.center i k.val - r) (H.center i k.val + r)}

lemma box_mass (i : Fin a) (j : Fin l) (hr : 0 ≤ r) :
    (cubeLaw m).real (H.box i j r) ≤ (2*r)^(l-1) := by
  have ht := rect_small (fun k : {k : Fin l // k ≠ j} => H.coord i k.val)
    ((H.sep i).comp Subtype.val_injective) (fun k => H.center i k.val) hr
  have he : Fintype.card {k : Fin l // k ≠ j} = l-1 := by
    rw [Fintype.card_subtype_compl (fun k => k = j)]
    simp
  rw [he] at ht
  exact ht

include H in
lemma second_small (hk : 0 < κ) (hr : 0 ≤ r) :
    (cubeLaw m).real {x | ∃ i, |(V x).A.second i| ≤ r} ≤
      (a:ℝ)*l*(2*(r/κ))^(l-1) := by
  have hs : {x | ∃ i, |(V x).A.second i| ≤ r} ⊆ ⋃ i, ⋃ j, H.box i j (r/κ) := by
    rintro x ⟨i,hi⟩
    obtain ⟨j,hj⟩ := H.next x i
    refine Set.mem_iUnion.mpr ⟨i,Set.mem_iUnion.mpr ⟨j,?_⟩⟩
    intro k
    have h := (le_div_iff₀' hk).mpr ((hj k.val k.property).trans hi)
    change _ ≤ _ ∧ _ ≤ _
    constructor <;> linarith only [abs_le.mp h]
  have hstep (i : Fin a) :
      (cubeLaw m).real (⋃ j, H.box i j (r/κ)) ≤ l*(2*(r/κ))^(l-1) := by
    apply (measureReal_iUnion_fintype_le _).trans
    simpa using sum_le_sum (s:=univ) (fun j _ => H.box_mass i j (div_nonneg hr hk.le))
  apply ((measureReal_mono hs).trans (measureReal_iUnion_fintype_le _)).trans
  rw [mul_assoc (a:ℝ)]
  simpa using sum_le_sum (s:=univ) (fun i _ => hstep i)

end Selection
end DR
end FourTerm
