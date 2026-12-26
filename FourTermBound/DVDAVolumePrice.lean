module

public import FourTermBound.DVDAPrice
public import FourTermBound.DVDALatticeCyclic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Price
open DG.Mesh
attribute [local irreducible] npowRec
set_option exponentiation.threshold 4096
variable {b r : ℝ} {n d k : ℕ}

open FourTerm.DA.Lattice

lemma box_price (hb : 10^600 ≤ b) (hn : (n:ℝ) ≤ b^121) :
    (4*scale n)^n ≤ exp (b^123) := by
  have hp := one hb
  have ha : 0 < 4*scale n := mul_pos (by norm_num) (scale_pos _)
  have hu : 4*scale n ≤ b^125 := by
    unfold scale
    have hh := mul_le_mul_of_nonneg_right (high hb) (zero_le_one.trans hp)
    have he : 1024 ≤ b^4 := by
      linarith only [hh,high hb,pow_le_pow_right₀ hp (by decide : 2 ≤ 4)]
    linarith only [hn,one_le_pow₀ hp (n:=121),
      mul_le_mul_of_nonneg_right he (zero_le_one.trans (one_le_pow₀ hp (n:=121)))]
  apply (log_le_iff_le_exp (pow_pos ha _)).mp
  rw [log_pow]
  apply (mul_le_mul_of_nonneg_left (log_price hb ha hu) (Nat.cast_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans_eq (by ring)

lemma total_price {s : ℝ} (hb : 10^600 ≤ b) (hn : (n:ℝ) ≤ b^121)
    (hx : r ≤ exp (10^540*(level b)^4*log (a b))*s)
    (hs : s ≤ (4*scale n)^n*(k:ℝ)) :
    r ≤ exp (b^166)*k := by
  apply hx.trans
  apply (mul_le_mul_of_nonneg_left (hs.trans (mul_le_mul_of_nonneg_right
    (box_price hb hn) (Nat.cast_nonneg _))) (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  have hh : 100 ≤ b := by linarith only [high hb]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by
    linarith only [dense_price hb,step hh (by decide : 163 < 166),
      pow_le_pow_right₀ (one hb) (by decide : 123 ≤ 163),
      one_le_pow₀ (one hb) (n:=163)])) (Nat.cast_nonneg _)

lemma group_price (hb : 10^600 ≤ b) {x y : ℝ} (hy : 0 ≤ y)
    (hh : x ≤ 16*(exp (396000*b^40)*(y*16))) :
    2*exp (-(level b))*x ≤ y := by
  have he : 512 ≤ exp (level b-396000*b^40) := by
    unfold level
    linarith only [one_le_pow₀ (one hb) (n:=40),
      add_one_le_exp (1000000*b^40-396000*b^40)]
  have ht := mul_le_mul_of_nonneg_right he (mul_nonneg (exp_pos (396000*b^40)).le hy)
  rw [← mul_assoc,← mul_assoc,← exp_add,sub_add_cancel] at ht
  rw [mul_comm 2,mul_assoc,exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  linarith only [hh,ht]

end DA.Price
end FourTerm
