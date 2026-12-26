module

public import FourTermBound.DVPairException

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

lemma telescope (hk : 0 < k) (hN : k ≤ N) :
    (∑ i ∈ Ico k N, ((both N (i+1)).card:ℝ)) ≤ 9*(N:ℝ)^2/k := by
  let f (i : ℕ) := -(9*(N:ℝ)^2/i)
  have he (i : ℕ) (hi : i ∈ Ico k N) :
      ((both N (i+1)).card:ℝ) ≤ f (i+1)-f i := by
    have hp : 0 < (i:ℝ) := by exact_mod_cast hk.trans_le (mem_Ico.mp hi).1
    apply (both_cap (Nat.succ_pos _) (mem_Ico.mp hi).2).trans
    unfold f
    simp only [Nat.cast_succ]
    field_simp
    nlinarith only [sq_nonneg (N:ℝ)]
  apply (sum_le_sum he).trans
  rw [sum_Ico_sub f hN]
  unfold f
  rw [sub_neg_eq_add]
  exact add_le_of_nonpos_left (by apply neg_nonpos.mpr; positivity)

lemma rare (hk : 0 < k) (hN : k ≤ N) :
    ((exceptional N k).card:ℝ)*k ≤ 18*(N:ℝ)^2 := by
  have hn : 1 ≤ (N:ℝ) := by exact_mod_cast hk.trans_le hN
  have hs : ((band N).card:ℝ) ≤ 3*(N:ℝ) := by
    rw [band_size,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    linarith only [hn]
  unfold exceptional
  apply (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (card_union_le _ _)) (Nat.cast_nonneg _)).trans
  rw [Nat.cast_add,card_product,Nat.cast_mul,add_mul,mul_right_comm]
  have ha := mul_le_mul (band_cap hN) hs (Nat.cast_nonneg _) (by positivity)
  have hb : (↑((Ico k N).biUnion fun i => both N (i+1)).card:ℝ)*k ≤ 9*(N:ℝ)^2 := by
    apply (le_div_iff₀ (by positivity : (0:ℝ) < k)).mp
    apply (Nat.cast_le.mpr card_biUnion_le).trans
    rw [Nat.cast_sum]
    exact telescope hk hN
  linarith only [ha,hb]

end DG
end FourTerm
