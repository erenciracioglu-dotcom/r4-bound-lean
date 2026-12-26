module

public import FourTermBound.DVPairRare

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

def level (R : ℝ) := ⌈exp R⌉₊

lemma level_pos (R : ℝ) : 0 < level R :=
  Nat.ceil_pos.mpr (exp_pos _)

lemma level_upper (hr : 100 ≤ R) : (level R:ℝ) ≤ exp (2*R) := by
  apply (Nat.ceil_lt_add_one (exp_pos R).le).le.trans
  rw [two_mul,exp_add]
  have he : 2 ≤ exp R := by linarith only [hr,add_one_le_exp R]
  nlinarith only [he]

lemma proportion (hr : 100 ≤ R) (hn : exp R ≤ (N:ℝ))
    (hs : (N:ℝ)^2 ≤ exp (R/4)*s.card)
    (hy : ∀ i ∈ s, ∀ j ∈ s, i-j ∈ square N) (i : Pair) (hi : i ∈ s) :
    ((s.filter fun j => ¬ primitive N (level R) (i-j)).card:ℝ) ≤ exp (-(R/2))*s.card := by
  have hk := level_pos R
  have ht : level R ≤ N := Nat.ceil_le.mpr hn
  have he : (s.filter fun j => ¬ primitive N (level R) (i-j)).card ≤ (exceptional N (level R)).card := by
    apply card_le_card_of_injOn (fun j => i-j)
    · intro j hj
      exact exceptional_mem (hk.trans_le ht) hk (hy i hi j (mem_filter.mp hj).1) (mem_filter.mp hj).2
    exact fun _ _ _ _ h => sub_right_injective h
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (level R:ℝ))
  apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (Nat.cast_nonneg _)).trans
  apply (rare hk ht).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _)
    (by positivity : 0 ≤ exp (-(R/2))*s.card))
  apply (mul_le_mul (by linarith only [hr,add_one_le_exp (R/4)] : 18 ≤ exp (R/4))
    hs (sq_nonneg _) (exp_pos _).le).trans
  rw [← mul_assoc,mul_right_comm (exp (-(R/2))),← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

end DG
end FourTerm
