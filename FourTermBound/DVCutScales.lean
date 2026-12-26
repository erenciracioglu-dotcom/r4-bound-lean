module

public import FourTermBound.DVTwoCuts
public import FourTermBound.DVSmoothScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {y x B T ε : ℝ} {n m d : ℕ}

def cutScale (y : ℝ) := exp (-(y^20))
def rawCap (y : ℝ) := exp (y^2)
def afterMargin (y : ℝ) := exp (-(y^2))

lemma rawCap_ge (hy : 100 ≤ y) : y ≤ rawCap y := by
  unfold rawCap
  exact (le_self_pow₀ (by linarith only [hy]) (by decide : (2:ℕ) ≠ 0)).trans
    (by linarith only [add_one_le_exp (y^2)])

lemma cutScale_small (hy : 100 ≤ y) : cutScale y ≤ 1/10 := by
  have h := le_self_pow₀ (show 1 ≤ y by linarith) (by decide : (20:ℕ) ≠ 0)
  rw [cutScale,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [hy,h,add_one_le_exp (y^20)])

lemma loss_formula (hx : 100 ≤ x) (he : 0 ≤ ε)
    (hd : (d:ℝ) ≤ x) (hm : (m:ℝ) ≤ x) (hb : exp B ≤ x) (hT : 0 ≤ T) (hu : T ≤ x) :
    testLoss d m B T ε ≤ ε*x^10 := by
  have h₁ : 1 ≤ x := by linarith only [hx]
  have h₂ : 1 + (m:ℝ)*T + 1 ≤ x^3 := by
    have h := mul_le_mul hm hu hT (by linarith only [hx])
    linarith only [h,power_step hx (by decide : 2 < 3),one_le_pow₀ h₁ (n:=2)]
  have h₃ : (d:ℝ)*(d*(exp B*ε*(1+m*T+1))) ≤ x*(x*(x*ε*x^3)) := by
    gcongr
  have h₄ : (m:ℝ)*(ε*T) ≤ x*(ε*x) := by gcongr
  unfold testLoss horizontalCost
  calc
    _ ≤ x*(ε+x*(x*(x*ε*x^3)))+x*(x*(ε*x)) := by gcongr
    _ = ε*(x+x^7+x^3) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ he
      linarith only [power_step hx (by decide : 7 < 10),
        le_self_pow₀ h₁ (by decide : (7:ℕ) ≠ 0),pow_le_pow_right₀ h₁ (by decide : 3 ≤ 7),hx]

lemma raw_loss (hy : 100 ≤ y) (hd : (d:ℝ) ≤ y) (hm : (m:ℝ) ≤ y) (hb : B ≤ y)
    (hT : 0 ≤ T) (hu : T ≤ rawCap y) :
    testLoss d m B T (cutScale y) * rawCap y ≤ afterMargin y := by
  have hc := rawCap_ge hy
  have hl : exp B ≤ rawCap y :=
    exp_monotone (hb.trans (le_self_pow₀ (by linarith only [hy]) (by decide : (2:ℕ) ≠ 0)))
  apply le_trans (mul_le_mul_of_nonneg_right
    (loss_formula (hy.trans hc) (show 0 ≤ cutScale y from (exp_pos _).le) (hd.trans hc) (hm.trans hc) hl hT hu)
    (show 0 ≤ rawCap y from (exp_pos _).le))
  rw [mul_assoc,← pow_succ,show (10:ℕ)+1=11 from rfl,rawCap,cutScale,afterMargin,
      ← exp_nat_mul,← exp_add]
  apply exp_monotone
  norm_num only [Nat.cast_ofNat]
  linarith only [power_step hy (by decide : 2 < 20),sq_nonneg y]

lemma cut_cost (hy : 100 ≤ y) (h : (n:ℝ) ≤ y^2) :
    shiftLoss n (cutScale y) ≤ y^23 := by
  have h₁ : 1 ≤ y := by linarith
  have h₂ : 1 ≤ y^2 := one_le_pow₀ h₁
  have he : log (4*((n:ℝ)+1)/cutScale y) ≤ y^21 := by
    rw [cutScale,log_div (by positivity) (exp_pos _).ne',log_exp]
    linarith only [h,h₂,log_le_sub_one_of_pos (by positivity : (0:ℝ) < 4*(n+1)),
      power_step hy (by decide : 20 < 21),pow_le_pow_right₀ h₁ (by decide : 2 ≤ 20)]
  unfold shiftLoss
  apply le_trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  rw [show (23:ℕ) = 2+21 from rfl,pow_add]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma cut_margin (hy : 100 ≤ y) (hn : (n:ℝ) ≤ y) (hd : (d:ℝ) ≤ y) :
    afterMargin y + 2*cutScale y*(n+d:ℝ)*rawCap y + 2*cutScale y*n*rawCap y < exp (-y) := by
  have hc := rawCap_ge hy
  have h₁ : 0 < cutScale y := exp_pos _
  have h₂ : 0 < rawCap y := exp_pos _
  have h₃ : cutScale y * rawCap y ^ 2 ≤ afterMargin y := by
    rw [cutScale,rawCap,afterMargin,← exp_nat_mul,← exp_add]
    apply exp_monotone
    norm_num only [Nat.cast_ofNat]
    linarith only [power_step hy (by decide : 2 < 20),sq_nonneg y]
  have h₄ : 7 * afterMargin y < exp (-y) := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 7 ≤ exp 6 by linarith only [add_one_le_exp 6]) (show 0 ≤ afterMargin y from (exp_pos _).le))
    rw [afterMargin,← exp_add]
    apply exp_lt_exp.mpr
    nlinarith only [hy]
  have h₅ := mul_le_mul_of_nonneg_right (hn.trans hc) (mul_pos h₁ h₂).le
  have h₆ := mul_le_mul_of_nonneg_right (hd.trans hc) (mul_pos h₁ h₂).le
  linarith only [h₃,h₄,h₅,h₆]

end FourTerm
