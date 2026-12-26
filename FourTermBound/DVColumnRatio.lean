module

public import FourTermBound.DVColumnLength

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {V : Progressions n}

structure Long (V : Progressions n) (L : ℕ) (b : ℝ) : Prop where
  inside : ∀ k, V.axis k ⊆ Ico (0:ℤ) (L:ℤ)
  length : ∀ k, (L:ℝ)*exp (-b) ≤ V.len k

lemma Long.subset (h : Long V L b) (j : ℕ) : cubes j V ⊆ mats n j L := by
  intro X hx
  exact Fintype.mem_piFinset.mpr fun k => choices_pool (h.inside k) _ (Fintype.mem_piFinset.mp hx k)

lemma Long.ratio (h : Long V L b) (hb : 100 ≤ b) (hL : 0 < L) (hj : j ≤ 3) (k : Fin n) :
    ((pool j L).card:ℝ) ≤ exp (8*b) * (choices j (V.axis k)).card := by
  let M := (V.len k-1)/4+1
  have hM : (V.len k:ℝ) ≤ 4*M := by
    exact_mod_cast (show V.len k ≤ 4*M by unfold M; omega)
  have he := h.length k
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at he
  have hp : 1 ≤ (L:ℝ) := by exact_mod_cast hL
  have ha : 2*(L:ℝ)+1 ≤ exp (2*b)*M := by
    calc
      _ ≤ 3*(L:ℝ) := by linarith only [hp]
      _ ≤ 12*exp b*M := by nlinarith only [he,mul_le_mul_of_nonneg_right hM (exp_pos b).le]
      _ ≤ _ := by
        rw [two_mul,exp_add]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith only [hb,add_one_le_exp b]) (exp_pos b).le)
          (Nat.cast_nonneg _)
  rw [pool_size,axes_count]
  push_cast
  apply (pow_le_pow_left₀ (by positivity) ha (j+1)).trans
  rw [mul_pow,← exp_nat_mul]
  apply mul_le_mul _ _ (by positivity) (exp_pos _).le
  · apply exp_monotone
    have h' : ((j+1:ℕ):ℝ) ≤ 4 := by exact_mod_cast (show j+1 ≤ 4 by omega)
    nlinarith only [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*b by linarith only [hb])]
  exact_mod_cast lower_count hj (V.nonempty k)

lemma Long.total (h : Long V L b) (hb : 100 ≤ b) (hL : 0 < L) (hj : j ≤ 3) :
    ((mats n j L).card:ℝ) ≤ exp (n*(8*b)) * (cubes j V).card := by
  rw [mats,cubes,Fintype.card_piFinset,Fintype.card_piFinset,Nat.cast_prod,Nat.cast_prod]
  have he := prod_le_prod₀ (s:=univ (α:=Fin n)) (fun _ _ => Nat.cast_nonneg (α:=ℝ) (pool j L).card)
    (fun k _ => h.ratio hb hL hj k)
  simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← exp_nat_mul] using he

theorem Long.compare (h : Long V L b) (hb : 100 ≤ b) (hL : 0 < L) (hj : j ≤ 3)
    (P : Table n j → Prop) :
    freq (cubes j V) P ≤ exp (n*(8*b)) * freq (mats n j L) P :=
  freq.restrict (present _ _) (h.subset j) (h.total hb hL hj) P

end Count
end Cubes
end FourTerm
