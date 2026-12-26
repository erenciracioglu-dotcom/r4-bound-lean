module

public import FourTermBound.DVRefresh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
variable {α β : Type} {s t : Finset α} {P Q : α → Prop} {u : Finset β}

def freq (s : Finset α) (P : α → Prop) := avg s (fun i => if P i then 1 else 0)

lemma freq.eq (s : Finset α) (P : α → Prop) [h : DecidablePred P] :
    freq s P = ((s.filter P).card:ℝ)/s.card := by
  have he : h = (fun x => Classical.propDecidable (P x)) := Subsingleton.elim _ _
  subst h
  simp [freq,avg]

lemma freq.nn (s : Finset α) (P : α → Prop) : 0 ≤ freq s P := by
  rw [freq.eq]; positivity

lemma freq.le (s : Finset α) (P : α → Prop) : freq s P ≤ 1 := by
  rw [freq.eq]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (card_filter_le _ _)) (Nat.cast_nonneg _)

lemma freq.mono (h : ∀ a ∈ s, P a → Q a) : freq s P ≤ freq s Q := by
  apply avg.mono
  intro i hi
  by_cases he : P i
  · simp [he,h i hi he]
  simp [he]
  split <;> norm_num

lemma freq.union (A : β → α → Prop) (h : ∀ i ∈ s, P i → ∃ j ∈ u, A j i) :
    freq s P ≤ ∑ j ∈ u, freq s (A j) := by
  by_cases hs : s.Nonempty
  · simpa only [Rule.prob,Rule.uniform_apply,freq] using
      Rule.union_bound (Q:=Rule.uniform s hs) (P:=P) (s:=u) A h
  have he := not_nonempty_iff_eq_empty.mp hs
  simp [he,freq,avg]

lemma freq.restrict {c : ℝ} (hs : s.Nonempty) (hi : s ⊆ t) (hc : (t.card:ℝ) ≤ c*s.card)
    (P : α → Prop) : freq s P ≤ c * freq t P := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have ht : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr (hs.mono hi)
  rw [freq.eq,freq.eq]
  have hu : ((s.filter P).card:ℝ) ≤ (t.filter P).card :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hi))
  rw [← mul_div_assoc,div_le_div_iff₀ hp ht]
  nlinarith only [mul_le_mul_of_nonneg_right hu ht.le,
    mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) (t.filter P).card)]

lemma freq.pi [Fintype β] [DecidableEq β] (S : β → Finset α) (A : β → α → Prop) :
    freq (Fintype.piFinset S) (fun x => ∀ i, A i (x i)) = ∏ i, freq (S i) (A i) := by
  have eq : (Fintype.piFinset S).filter (fun x => ∀ i, A i (x i)) =
      Fintype.piFinset (fun i => (S i).filter (A i)) := by
    ext x
    simp only [mem_filter,Fintype.mem_piFinset,forall_and]
  simp only [freq.eq,eq,Fintype.card_piFinset,Nat.cast_prod,prod_div_distrib]

end Cubes
end FourTerm
