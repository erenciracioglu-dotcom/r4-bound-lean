module

public import FourTermBound.DVDFPairCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {B n L : ℝ} {k d : ℕ}

variable {r : ℕ}
variable (hb : 100 ≤ B)
include hb

lemma damping_small : (B^16)⁻¹ ≤ exp (-2) := by
  rw [exp_neg]
  apply inv_anti₀ (exp_pos _)
  have ht : exp 2 ≤ 16 := by
    rw [show (2:ℝ) = 1+1 by norm_num,exp_add]
    apply le_trans _ (show (4:ℝ)*4 ≤ 16 by norm_num)
    exact mul_le_mul one_exp one_exp (exp_pos _).le (by norm_num)
  exact ht.trans ((show 16 ≤ B by linarith only [hb]).trans
    (le_self_pow₀ (by linarith only [hb]) (by decide)))

lemma high_gain (hk : 100*B ≤ k) :
    ((B^16)⁻¹)^k * exp (100*B) ≤ exp (-(100*B)) := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (damping_small hb) k)
    (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  linarith only [hk]

lemma high_price (hr : (r:ℝ) ≤ 2*B^16) :
    r*(2*exp (-(100*B))) ≤ 2*(B^2)⁻¹ := by
  have hp : 0 < B := by linarith only [hb]
  rw [← div_eq_mul_inv,le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hr (by positivity)) (by positivity))
  calc
    _ = 2 * (2*B^18) * exp (-(100*B)) := by ring
    _ ≤ 2 * (exp B * exp B^18) * exp (-(100*B)) := by
      have hh : 2 ≤ exp B := by linarith only [hb,add_one_le_exp B]
      have ht : B ≤ exp B := by linarith only [add_one_le_exp B]
      gcongr
    _ ≤ 2 := by
      rw [mul_assoc 2,← exp_nat_mul,← exp_add,← exp_add]
      apply mul_le_of_le_one_right (by norm_num)
      rw [exp_le_one_iff]
      norm_num
      linarith only [hb]

lemma joined_price (hr : (r:ℝ) ≤ 2*B^16) {f : ℕ → ℝ}
    (hf : ∀ k : ℕ, 1 ≤ k → k ≤ r → f k ≤ damping B ^ k + 2*exp (-(100*B))) :
    ∑ j ∈ range r, f (j+1) ≤ 4*(B^2)⁻¹ := by
  apply (sum_le_sum (s:=range r) (fun j hj => hf (j+1) (Nat.succ_pos _) (mem_range.mp hj))).trans
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [high_price hb hr,damp_sum hb r]

end DF.Tensor
end FourTerm
