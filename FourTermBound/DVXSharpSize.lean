module

public import FourTermBound.DVXSharpSparse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG DC DA.Price
attribute [local irreducible] npowRec
set_option exponentiation.threshold 4096
variable {b : ℝ}

/-- The rank before rounding is at most a constant times `b^120`. -/
lemma sharpRank_le (hD : (10:ℝ)^600 ≤ b) : DG.Model.sharpRank b ≤ 10^544*b^120 := by
  have h1 := one_le_pow₀ (one hD) (n:=120)
  unfold DG.Model.sharpRank level
  linarith only [h1]

lemma log_a_le (hD : (10:ℝ)^600 ≤ b) : log (a b) ≤ 21*log b := by
  have hl : a b ≤ b^21 := by
    unfold a
    exact (mul_le_mul_of_nonneg_right (high hD) (by positivity : 0 ≤ b^20)).trans
      (le_of_eq (by ring))
  have he := log_le_log (level_ok hD).pos hl
  rw [log_pow] at he
  push_cast at he
  exact he

lemma one_le_log (hD : (10:ℝ)^600 ≤ b) : 1 ≤ log b := by
  have h1 : (1:ℝ) - (10:ℝ)⁻¹ ≤ log 10 := Real.one_sub_inv_le_log_of_pos (by norm_num)
  have h2 : log ((10:ℝ)^600) ≤ log b := log_le_log (by positivity) hD
  rw [log_pow] at h2
  push_cast at h2
  linarith only [h1,h2]

/-- The size loss before rounding is at most a constant times
`b^160 * log b`. -/
lemma sharpLoss_le (hD : (10:ℝ)^600 ≤ b) :
    DG.Model.sharpLoss b ≤ 10^566*(b^160*log b) := by
  have hb := one hD
  have h0 : (0:ℝ) ≤ b := zero_le_one.trans hb
  have hl := one_le_log hD
  have t1 : 10^540*(level b)^4*log (a b) ≤ 10^540*(level b)^4*(21*log b) :=
    mul_le_mul_of_nonneg_left (log_a_le hD) (by unfold level; positivity)
  have e1 : (10:ℝ)^540*(level b)^4*(21*log b) = 21*10^564*(b^160*log b) := by
    unfold level
    ring
  have t2 : b^123 ≤ b^160*log b :=
    (pow_le_pow_right₀ hb (by decide : 123 ≤ 160)).trans
      (le_mul_of_one_le_right (pow_nonneg h0 _) hl)
  have t3 : b^40 ≤ b^160*log b :=
    (pow_le_pow_right₀ hb (by decide : 40 ≤ 160)).trans
      (le_mul_of_one_le_right (pow_nonneg h0 _) hl)
  have hx : 0 ≤ b^160*log b := mul_nonneg (pow_nonneg h0 _) (zero_le_one.trans hl)
  rw [e1] at t1
  unfold DG.Model.sharpLoss
  linarith only [t1,t2,t3,hx]

/-- The loss in the correlation before rounding is at most a constant times
`b^160 * log b`. -/
lemma sharpGap_le (hD : (10:ℝ)^600 ≤ b) : sharpGap b ≤ 10^567*(b^160*log b) := by
  have hb := one hD
  have h0 : (0:ℝ) ≤ b := zero_le_one.trans hb
  have hl := one_le_log hD
  have t4 : b^44 ≤ b^160*log b :=
    (pow_le_pow_right₀ hb (by decide : 44 ≤ 160)).trans
      (le_mul_of_one_le_right (pow_nonneg h0 _) hl)
  have t5 : b^120 ≤ b^160*log b :=
    (pow_le_pow_right₀ hb (by decide : 120 ≤ 160)).trans
      (le_mul_of_one_le_right (pow_nonneg h0 _) hl)
  have hx : 0 ≤ b^160*log b := mul_nonneg (pow_nonneg h0 _) (zero_le_one.trans hl)
  unfold sharpGap
  linarith only [sharpLoss_le hD,sharpRank_le hD,t4,t5,hx]

end DX
end FourTerm
