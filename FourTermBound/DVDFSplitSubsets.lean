module

public import FourTermBound.DVDFPairSubsets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor.Link
variable {β : Type} [DecidableEq β] {s t u v : Finset β} {r : ℕ}

lemma in_out (hu : u ⊆ t) (hv : v ⊆ s \ t) :
    Disjoint u v := disjoint_left.mpr fun _ hi hj => (mem_sdiff.mp (hv hj)).2 (hu hi)

lemma inter_part (a t : Finset β) : a ∩ t ∪ a \ t = a := by
  ext i
  simp only [mem_inter,mem_union,mem_sdiff]
  tauto

lemma split_sum (ht : t ⊆ s) (r : ℕ) (f : Finset β → ℝ) :
    ∑ a ∈ shortSets s r, f a =
    ∑ u ∈ t.powerset, ∑ v ∈ shortSets (s \ t) r,
      if u.card+v.card ≤ r then f (u ∪ v) else 0 := by
  let A := (t.powerset ×ˢ shortSets (s \ t) r).filter
    (fun p => p.1.card + p.2.card ≤ r)
  have he : (∑ p ∈ A, f (p.1 ∪ p.2)) =
      ∑ u ∈ t.powerset, ∑ v ∈ shortSets (s \ t) r,
        if u.card+v.card ≤ r then f (u ∪ v) else 0 := by
    unfold A
    rw [sum_filter,sum_product]
  rw [← he]
  apply sum_bij' (fun a _ => (a ∩ t,a \ t)) (fun p _ => p.1 ∪ p.2)
  · intro a ha
    obtain ⟨hs,hc⟩ := mem_short.mp ha
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr inter_subset_right,
      mem_short.mpr ⟨sdiff_subset_sdiff hs (Subset.refl _),
        (card_le_card sdiff_subset).trans hc⟩⟩,?_⟩
    simpa only [card_inter_add_card_sdiff] using hc
  · intro p hp
    obtain ⟨hp,hc⟩ := mem_filter.mp hp
    obtain ⟨hu,hv⟩ := mem_product.mp hp
    have hh := mem_powerset.mp hu
    have hi := (mem_short.mp hv).1
    exact mem_short.mpr ⟨union_subset (hh.trans ht) (hi.trans sdiff_subset),
      (card_union_le _ _).trans hc⟩
  · intro a _
    exact inter_part a t
  · intro p hp
    obtain ⟨hu,hv⟩ := mem_product.mp (mem_filter.mp hp).1
    have hh := mem_powerset.mp hu
    have hi := (mem_short.mp hv).1
    apply Prod.ext <;> ext i <;> simp only [mem_inter,mem_union,mem_sdiff]
    · exact ⟨fun z => z.1.resolve_right (fun hj => (mem_sdiff.mp (hi hj)).2 z.2),
        fun z => ⟨Or.inl z,hh z⟩⟩
    exact ⟨fun z => z.1.resolve_left (fun hj => z.2 (hh hj)),
      fun z => ⟨Or.inr z,(mem_sdiff.mp (hi z)).2⟩⟩
  intro a _
  exact congrArg f (inter_part a t).symm


end DF.Tensor.Link
end FourTerm
