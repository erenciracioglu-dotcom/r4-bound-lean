module

public import FourTermBound.DVRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace avg
variable {α β : Type} {s : Finset α} {f : α → ℝ} {b : ℝ}

/-- Select an entire class while preserving the lower bound for the conditional mean. -/
lemma class_select [DecidableEq β] (key : α → β) (hs : s.Nonempty) (h : b < avg s f) :
    ∃ x ∈ s, b < avg (s.filter fun y => key y = key x) f := by
  have h₀ : 0 < avg s (fun x => f x - b) := by
    rw [avg.sub,avg.const hs]
    exact sub_pos.mpr h
  have he : (∑ a ∈ s.image key, ∑ x ∈ s, if key x = a then f x - b else 0) =
      ∑ x ∈ s, (f x - b) := by
    rw [sum_comm]
    exact sum_congr rfl fun x hx => by simp [mem_image_of_mem key hx]
  obtain ⟨a,_,ha⟩ := sum_pos_select (((pos_iff hs).mp h₀).trans_eq he.symm)
  rw [← sum_filter] at ha
  obtain ⟨x,hx,_⟩ := sum_pos_select ha
  have hm := mem_filter.mp hx
  refine ⟨x,hm.1,?_⟩
  rw [hm.2]
  have hn : (s.filter fun y => key y = a).Nonempty := ⟨x,hx⟩
  have he := (pos_iff hn).mpr ha
  rw [avg.sub,avg.const hn] at he
  exact sub_pos.mp he

/-- For an unnormalized restriction, pay only for the number of classes. -/
lemma restrict_select [DecidableEq β] (key : α → β)
    (h : ((s.image key).card:ℝ) * b < avg s f) :
    ∃ a ∈ s.image key, b < avg s (fun x => if key x = a then f x else 0) := by
  by_contra! bad
  apply (not_le_of_gt h)
  have he := sum_le_sum bad
  rw [commute_sum,sum_const,nsmul_eq_mul] at he
  convert he using 1
  apply avg.congr
  intro x hx
  simp [mem_image_of_mem key hx]
end avg

namespace Smoothing
variable {n d q : ℕ} {α : Type}

lemma rems_in (hq : 0 < q) (x : Pt n) :
    rems q x ∈ (⟨n,fun _ => q,fun _ => hq⟩ : Box).sites := by
  rw [Box.mem]
  have hp : 0 < (q:ℤ) := by omega
  exact fun i => ⟨Int.emod_nonneg _ hp.ne',Int.emod_lt_of_pos _ hp⟩

lemma two_keys (hq : 0 < q) (s : Finset α) (x : α → Pt n) (y : α → Pt d) :
    (s.image (fun a => (rems q (x a),rems q (y a)))).card ≤ q^(n+d) := by
  let I : Box := ⟨n,fun _ => q,fun _ => hq⟩
  let J : Box := ⟨d,fun _ => q,fun _ => hq⟩
  have h : (s.image (fun a => (rems q (x a),rems q (y a)))) ⊆ I.sites ×ˢ J.sites := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact mem_product.mpr ⟨rems_in hq _,rems_in hq _⟩
  apply (card_le_card h).trans
  rw [card_product,I.card,J.card,pow_add]
  simp [I,J]

end Smoothing
end FourTerm
