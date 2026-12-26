module

public import FourTermBound.DVLate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


def chartWidth (x w : ℝ) := exp (-(4*x))*w
def localLip (x : ℝ) := exp (x^100006)
def localMargin (x : ℝ) := exp (-(x^100010))/2
def localRadius (x : ℝ) := exp (-(x^105000))
def residueCost (x : ℝ) := x^46000

variable {x w : ℝ} {d m : ℕ}

lemma power_step (hx : 100 ≤ x) {i j : ℕ} (h : i < j) : 100*x^i ≤ x^j := by
  have hu : 1 ≤ x := by linarith
  calc
    100*x^i ≤ x*x^i := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = x^(i+1) := by rw [pow_succ,mul_comm]
    _ ≤ x^j := pow_le_pow_right₀ hu h

lemma radius_small (hx : 100 ≤ x) : localRadius x ≤ 1/2 := by
  have h : 1 ≤ x^105000 := one_le_pow₀ (by linarith only [hx])
  rw [localRadius,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [h,add_one_le_exp (x^105000)])

lemma local_error (hx : 100 ≤ x) (hd : (d:ℝ) ≤ x) :
    2*(localLip x*(2+d)*localRadius x) ≤ localMargin x := by
  have h : 1 ≤ x := by linarith
  have a := le_self_pow₀ h (by decide : (100010:ℕ) ≠ 0)
  have b := pow_le_pow_right₀ h (by decide : 100006 ≤ 100010)
  have c := power_step hx (by decide : 100010 < 105000)
  unfold localLip localRadius localMargin
  rw [le_div_iff₀ (by norm_num), ← log_le_log_iff (by positivity) (exp_pos _),log_exp,
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_exp,log_exp]
  linarith only [a,b,c,hx,hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    log_le_sub_one_of_pos (by positivity : (0:ℝ) < 2 + d)]

lemma chart_bounds (hx : 100 ≤ x) (hw : 0 < w) :
    0 < chartWidth x w ∧ chartWidth x w ≤ w :=
  ⟨mul_pos (exp_pos _) hw,mul_le_of_le_one_left hw.le
    (exp_le_one_iff.mpr (by linarith only [hx]))⟩

lemma final_upper (hx : 100 ≤ x) (hw : 0 < w) (hm : 0 < m) :
    chartWidth x w/m * localRadius x ≤ w := by
  have h := chart_bounds hx hw
  exact (mul_le_of_le_one_right (div_nonneg h.1.le (Nat.cast_nonneg m))
    ((radius_small hx).trans (by norm_num))).trans
      ((div_le_self h.1.le (by exact_mod_cast hm : (1:ℝ) ≤ m)).trans h.2)

lemma final_lower (hx : 100 ≤ x) (hw : 0 < w) (hm : 0 < m)
    (hb : log m ≤ residueCost x) :
    w * exp (-(x ^ 110000)) ≤ chartWidth x w/m * localRadius x/4 := by
  have h : 1 ≤ x := by linarith
  have a := le_self_pow₀ h (by decide : (105000:ℕ) ≠ 0)
  have b := pow_le_pow_right₀ h (by decide : 46000 ≤ 105000)
  have c := power_step hx (by decide : 105000 < 110000)
  unfold residueCost at hb
  unfold chartWidth localRadius
  rw [← log_le_log_iff (by positivity) (by positivity),
      log_mul hw.ne' (exp_pos _).ne',log_exp,log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_div (by positivity) (by positivity),
      log_mul (by positivity) (by positivity),log_exp,log_exp]
  linarith only [a,b,c,hx,hb,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]

end FourTerm
