module

public import FourTermBound.DVDACommon

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Walk
variable {G : Type} [AddCommGroup G] {A B U S : Finset G}
  {x y z : G} {a b r s t ε : ℝ}

def keep (A B U : Finset G) (r : ℝ) :=
  U.filter fun x => ((bad A B U r x).card:ℝ) ≤ U.card/4

def middle (A B U : Finset G) (r : ℝ) (x z : G) :=
  U \ (bad A B U r x ∪ bad A B U r z)

lemma keep_sub (A B U : Finset G) (r : ℝ) : keep A B U r ⊆ U := filter_subset _ _

lemma keep_large (h : 50*loss A B U r ≤ (U.card:ℝ)^2) (hu : (0:ℝ) < U.card) :
    (U.card:ℝ)/2 ≤ (keep A B U r).card := by
  let S := keep A B U r
  have hl (x) (hx : x ∈ U \ S) : (U.card:ℝ)/4 ≤ (bad A B U r x).card := by
    rw [mem_sdiff] at hx
    exact le_of_not_ge (fun ha => hx.2 (mem_filter.mpr ⟨hx.1,ha⟩))
  have hs : (U.card:ℝ)-(S.card:ℝ) = ((U \ S).card:ℝ) := by
    have ha : S ⊆ U := keep_sub _ _ _ _
    rw [card_sdiff_of_subset ha,Nat.cast_sub (card_le_card ha)]
  have ht := (sum_le_sum hl).trans (sum_le_sum_of_subset_of_nonneg
    (sdiff_subset (s:=U) (t:=S)) (fun _ _ _ => Nat.cast_nonneg _))
  rw [sum_const,nsmul_eq_mul,← hs] at ht
  change _ ≤ loss A B U r at ht
  apply le_of_mul_le_mul_right _ hu
  change _ ≤ (S.card:ℝ)*U.card
  linarith only [h,ht,sq_nonneg (U.card:ℝ)]

lemma middle_large (hx : x ∈ keep A B U r) (hz : z ∈ keep A B U r) :
    (U.card:ℝ)/2 ≤ (middle A B U r x z).card := by
  have hs : bad A B U r x ∪ bad A B U r z ⊆ U :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  rw [middle,card_sdiff_of_subset hs,Nat.cast_sub (card_le_card hs)]
  have hh : ((bad A B U r x ∪ bad A B U r z).card:ℝ) ≤
      (bad A B U r x).card + ((bad A B U r z).card:ℝ) := by
    exact_mod_cast card_union_le _ _
  linarith only [hh,(mem_filter.mp hx).2,(mem_filter.mp hz).2]

lemma middle_good (hy : y ∈ middle A B U r x z) :
    r ≤ (common A B x y).card ∧ r ≤ (common A B z y).card := by
  rw [middle,mem_sdiff,mem_union] at hy
  exact ⟨le_of_not_gt fun h => hy.2 (.inl (mem_filter.mpr ⟨hy.1,h⟩)),
    le_of_not_gt fun h => hy.2 (.inr (mem_filter.mpr ⟨hy.1,h⟩))⟩

end DG.Walk
end FourTerm
