module

public import FourTermBound.DVDICode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

lemma loss_budget (hb : 100 ≤ b) : b*lossRate b ≤ exp (-(b/100))/2 := by
  have h₁ : 16 ≤ exp 8 := by
    rw [show (8:ℝ) = 4+4 by norm_num,exp_add]
    nlinarith only [add_one_le_exp 4]
  have h₂ : 2*b ≤ exp (8+b/8) := by
    rw [exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le)
    linarith only [add_one_le_exp (b/8)]
  rw [le_div_iff₀ (by norm_num),mul_comm _ (2:ℝ),← mul_assoc]
  apply (mul_le_mul_of_nonneg_right h₂ (show 0 ≤ lossRate b from (exp_pos _).le)).trans
  rw [lossRate,← exp_add,exp_le_exp]
  linarith only [hb]

lemma Candidate.mass (R : Candidate b I) (hn : (I.n:ℝ) ≤ b) :
    (1-exp (-(b/100))/2)*R.V.support.card ≤ (R.inner.support.card:ℝ) := by
  have hr := loss_small R.big
  have hp : 0 ≤ 1-lossRate b := by linarith only [hr]
  have ha := prod_le_prod₀ (s:=univ)
    (fun i _ => mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) (R.V.len i)))
    (fun i _ => R.retain i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at ha
  have hh := one_add_mul_le_pow (show -2 ≤ -lossRate b by linarith only [hr]) I.n
  rw [← sub_eq_add_neg] at hh
  have hl := mul_le_mul_of_nonneg_right hn (show 0 ≤ lossRate b from (exp_pos _).le)
  rw [support_card,support_card]
  apply le_trans _ ha
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  linarith only [hh,hl,loss_budget R.big]

lemma score_retain {α : Type} {s t : Finset α} {f : α → ℝ} {u : ℝ}
    (hs : s.Nonempty) (ht : t.Nonempty) (h : t ⊆ s) (hu : 0 ≤ u)
    (hc : (1-u/2)*s.card ≤ (t.card:ℝ))
    (hf : ∀ x ∈ s, f x ≤ 1) (he : u ≤ avg s f) : u/2 ≤ avg t f := by
  have hp : 0 < (s.card:ℝ) := by exact_mod_cast card_pos.mpr hs
  have hq : 0 < (t.card:ℝ) := by exact_mod_cast card_pos.mpr ht
  have hh := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card h)) hu
  have hd := sum_le_sum (s:=s \ t) (fun i hi => hf i (mem_sdiff.mp hi).1)
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)] at hd
  rw [avg,le_div_iff₀ hp,← sum_sdiff h] at he
  rw [avg,le_div_iff₀ hq]
  linarith only [hc,he,hh,hd]

end DI
end FourTerm
