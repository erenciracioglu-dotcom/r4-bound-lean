module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Box

variable (I : Box) (S : Fin I.n → Prop)

def part : Box where
  n := Fintype.card {i // S i}
  H j := I.H ((Fintype.equivFin {i // S i}).symm j).val
  pos _ := I.pos _

def other : Box := I.part (fun i => ¬ S i)

def idx (j : Fin (I.part S).n) := (Fintype.equivFin {i // S i}).symm j

def posOf (i : Fin I.n) (hi : S i) : Fin (I.part S).n :=
  (Fintype.equivFin {i // S i}) ⟨i,hi⟩

@[simp] lemma idx_posOf (i : Fin I.n) (h : S i) :
    I.idx S (I.posOf S i h) = ⟨i,h⟩ := by simp [idx, posOf]

@[simp] lemma posOf_idx (j : Fin (I.part S).n) :
    I.posOf S (I.idx S j) (I.idx S j).property = j := by
  exact (Fintype.equivFin {i // S i}).apply_symm_apply j

lemma part_n : (I.part S).n ≤ I.n := by
  change Fintype.card {i // S i} ≤ _
  simpa using Fintype.card_subtype_le S

def extract (x : Pt I.n) : Pt (I.part S).n := fun j => x (I.idx S j).val

def glue (x : Pt (I.part S).n) (y : Pt (I.other S).n) : Pt I.n := fun i =>
  if hi : S i then x (I.posOf S i hi) else y (I.posOf (fun j => ¬ S j) i hi)

lemma glue_left (x : Pt (I.part S).n) (y : Pt (I.other S).n) :
    I.extract S (I.glue S x y) = x := by
  ext j
  simp only [extract, glue, dite_eq_left (I.idx S j).property, posOf_idx]

lemma glue_right (x : Pt (I.part S).n) (y : Pt (I.other S).n) :
    I.extract (fun i => ¬ S i) (I.glue S x y) = y := by
  ext j
  simp only [extract, glue, dite_eq_right (I.idx (fun i => ¬ S i) j).property, posOf_idx]

lemma glue_both (x : Pt I.n) :
    I.glue S (I.extract S x) (I.extract (fun i => ¬ S i) x) = x := by
  ext i
  by_cases h : S i <;> simp [glue, extract, h]

lemma extract_mem {x : Pt I.n} (h : x ∈ I.sites) : I.extract S x ∈ (I.part S).sites :=
  ((I.part S).mem _).mpr fun j => (I.mem _).mp h (I.idx S j)

lemma glue_mem {x : Pt (I.part S).n} {y : Pt (I.other S).n}
    (hx : x ∈ (I.part S).sites) (hy : y ∈ (I.other S).sites) :
    I.glue S x y ∈ I.sites := by
  rw [I.mem]
  intro i
  by_cases h : S i
  · rw [glue, dite_eq_left h]
    have hx' := ((I.part S).mem _).mp hx (I.posOf S i h)
    change 0 ≤ _ ∧ _ < (I.H (I.idx S (I.posOf S i h)).val : ℤ) at hx'
    rwa [idx_posOf] at hx'
  · rw [glue, dite_eq_right h]
    let U := fun i => ¬ S i
    have hy' := ((I.part U).mem _).mp hy (I.posOf U i h)
    change 0 ≤ _ ∧ _ < (I.H (I.idx U (I.posOf U i h)).val : ℤ) at hy'
    rwa [idx_posOf] at hy'

theorem sum_glue (f : Pt I.n → ℝ) :
    (∑ y ∈ (I.other S).sites, ∑ x ∈ (I.part S).sites, f (I.glue S x y)) =
    ∑ z ∈ I.sites, f z := by
  rw [← Finset.sum_product']
  refine sum_bij' (fun a _ => I.glue S a.2 a.1)
    (fun z _ => (I.extract (fun i => ¬ S i) z, I.extract S z)) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    exact I.glue_mem S (mem_product.mp ha).2 (mem_product.mp ha).1
  · intro z hz
    exact mem_product.mpr ⟨I.extract_mem _ hz, I.extract_mem _ hz⟩
  · intro a _
    exact Prod.ext (I.glue_right S _ _) (I.glue_left S _ _)
  · exact fun z _ => I.glue_both S z
  · exact fun a _ => rfl

end Box
end FourTerm
