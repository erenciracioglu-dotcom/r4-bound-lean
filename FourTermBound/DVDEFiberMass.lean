module

public import FourTermBound.DVDEFiber

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Branch
open Smoothing
variable {o p x₀ : Pt I.n}


lemma loss (h : Setting I b) :
    (I.n:ℝ)*exp (-(10*b^21)) ≤ exp (-(b^4)) := by
  have hn : (I.n:ℝ) ≤ exp b := by linarith only [h.dim,add_one_le_exp b]
  apply (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h.base,room h.base (by decide : 4 < 21),basic h.base (by decide : 0 < 4)]

lemma mass (h : Setting I b) (hv : Child I D o q V) (hh : (V.step:ℝ) ≤ exp (b^34))
    (ha : Matches V.step V.base p) :
    (1-exp (-(b^4)))*(fiber I V.step p).card ≤ (V.support.card:ℝ) := by
  have hb := h.base
  have hp : 0 ≤ 1-exp (-(10*b^21)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hf : 0 ≤ 1-exp (-(b^4)) := sub_nonneg.mpr
    (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have ht (i : Fin I.n) : (1-exp (-(10*b^21)))*(extra V).len i ≤ (V.len i:ℝ) := by
    have he : 0 < (V.len i:ℝ) := by exact_mod_cast V.nonempty i
    have hc := (le_log_iff_exp_le he).mp (h.side hv.lower hh i)
    have ha := mul_le_mul_of_nonneg_left hc (exp_pos (-(10*b^21))).le
    rw [← exp_add,neg_add_cancel,exp_zero] at ha
    simp only [extra,Nat.cast_add,Nat.cast_one]
    linarith only [ha,exp_pos (-(10*b^21))]
  have hu := prod_le_prod₀ (s:=univ)
    (fun i _ => mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) ((extra V).len i)))
    (fun i _ => ht i)
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] at hu
  apply le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (hv.covers ha))) hf)
  rw [DI.support_card,DI.support_card]
  apply le_trans _ hu
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun _ _ => Nat.cast_nonneg _)
  have hw := one_add_mul_le_pow (show -2 ≤ -exp (-(10*b^21)) by linarith only [hp]) I.n
  rw [← sub_eq_add_neg] at hw
  linarith only [hw,loss h]

end Branch

end DE
end FourTerm
