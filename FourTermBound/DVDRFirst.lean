module

public import FourTermBound.DVDRPairs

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

def Classes (c : α → ι) := ∀ j, MeasurableSet {x | c x = j}

lemma Classes.comp {c : α → ι} (h : Classes c) {β : Type} [MeasurableSpace β]
    {f : β → α} (hf : Measurable f) : Classes (fun x => c (f x)) :=
  fun j => hf (h j)

lemma Classes.use [Countable ι] {c : α → ι} (h : Classes c)
    {β : Type} [MeasurableSpace β] {f : ι → α → β} (hf : ∀ j, Measurable (f j)) :
    Measurable fun x => f (c x) x := by
  intro s hs
  have he : (fun x => f (c x) x) ⁻¹' s = ⋃ j, {x | c x = j} ∩ (f j ⁻¹' s) := by
    ext x
    simp
  rw [he]
  exact MeasurableSet.iUnion fun j => (h j).inter (hf j hs)

lemma classes_vec {β : Type} [Countable ι] {f : α → ι → β}
    (h : ∀ i, Classes fun x => f x i) : Classes f := by
  intro j
  have he : {x | f x = j} = ⋂ i, {x | f x i = j i} := by ext x; simp [funext_iff]
  rw [he]
  exact MeasurableSet.iInter fun i => h i (j i)

def winners (w : Vec l) := univ.filter (fun j => ∀ k, w k ≤ w j)

lemma winners_mem (w : Vec l) (j : Fin l) : j ∈ winners w ↔ ∀ k, w k ≤ w j := by
  simp [winners]

lemma winners_nonempty (hl : 2 ≤ l) (w : Vec l) : (winners w).Nonempty := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ w ⟨⟨0,by omega⟩,mem_univ _⟩
  exact ⟨i,(winners_mem w i).mpr fun k => hi k (mem_univ _)⟩

def first (hl : 2 ≤ l) (w : Vec l) := (winners w).min' (winners_nonempty hl w)

lemma first_ge (hl : 2 ≤ l) (w : Vec l) (j : Fin l) : w j ≤ w (first hl w) :=
  (winners_mem w _).mp (min'_mem _ _) j

lemma first_iff (hl : 2 ≤ l) (w : Vec l) (j : Fin l) :
    first hl w = j ↔ j ∈ winners w ∧ ∀ k, k < j → k ∉ winners w := by
  constructor
  · rintro rfl
    exact ⟨min'_mem _ _,fun k h hk => h.not_ge (min'_le _ _ hk)⟩
  rintro ⟨hj,hh⟩
  exact le_antisymm (min'_le _ _ hj) (le_of_not_gt fun h => hh _ h (min'_mem _ _))

lemma first_classes (hl : 2 ≤ l) : Classes (first hl) := by
  have hw (j : Fin l) : MeasurableSet {w : Vec l | j ∈ winners w} := by
    simp only [winners_mem,Set.ofPred_forall]
    exact MeasurableSet.iInter fun k => measurableSet_le (measurable_pi_apply k) (measurable_pi_apply j)
  intro j
  simp only [first_iff,Set.ofPred_and,Set.ofPred_forall]
  exact (hw j).inter (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => (hw k).compl)

end DR
end FourTerm
