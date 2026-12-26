module

public import FourTermBound.DVPiecePlan

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}

namespace Plan
variable (P : Plan V q M) {x y : Fin n → ℕ}


def union := P.starts.biUnion fun x => (P.piece x).support

lemma union_sub : P.union ⊆ V.support := by
  intro z hz
  obtain ⟨x,hx,hz⟩ := mem_biUnion.mp hz
  exact P.inside hx hz

lemma count : P.union.card = ∑ x ∈ P.starts, (P.piece x).support.card :=
  card_biUnion P.distinct

lemma total :
    (∑ x ∈ P.starts, ((P.piece x).support.card:ℝ)) ≤ V.support.card := by
  rw [← Nat.cast_sum,← P.count]
  exact Nat.cast_le.mpr (card_le_card P.union_sub)

lemma exact_count :
    (P.union.card:ℝ) = ∏ i, ((P.group i).starts.card:ℝ)*(P.group i).len := by
  rw [P.count,Nat.cast_sum]
  simp only [DI.support_card,piece,sum_const,nsmul_eq_mul,starts,Fintype.card_piFinset,
    Nat.cast_prod,prod_mul_distrib]

lemma retention :
    (1-(n:ℝ)/M)*V.support.card ≤ (P.union.card:ℝ) := by
  have hm : 1 ≤ (M:ℝ) := by exact_mod_cast (show 1 ≤ M by linarith only [P.large])
  have hl := inv_le_one_of_one_le₀ hm
  have hp : 0 ≤ 1-(M:ℝ)⁻¹ := sub_nonneg.mpr hl
  rw [P.exact_count,DI.support_card]
  have he : 1-(n:ℝ)/M ≤ (1-(M:ℝ)⁻¹)^n := by
    rw [div_eq_mul_inv]
    simpa only [mul_neg,← sub_eq_add_neg] using
      one_add_mul_le_pow (show -2 ≤ -(M:ℝ)⁻¹ by linarith only [hl]) n
  apply (mul_le_mul_of_nonneg_right he (prod_nonneg fun i _ => Nat.cast_nonneg _)).trans
  have ht := Smoothing.prod_mono univ (fun i => (1-(M:ℝ)⁻¹)*(V.len i:ℝ))
    (fun i => ((P.group i).starts.card:ℝ)*(P.group i).len)
    (fun _ => mul_nonneg hp (Nat.cast_nonneg _)) (fun i => (P.group i).keep)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using ht

lemma omitted :
    ((V.support \ P.union).card:ℝ) ≤ (n:ℝ)/M * V.support.card := by
  rw [card_sdiff_of_subset P.union_sub,Nat.cast_sub (card_le_card P.union_sub)]
  linarith only [P.retention]

end Plan
end DN.Parts
end FourTerm
