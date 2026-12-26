module

public import FourTermBound.DVDT

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B E K T P

namespace DT
variable {j d q g : ℕ} {x μ : ℝ}

theorem step_cost (hx : 100 ≤ x) (hq : (q:ℝ) ≤ exp x) (hg : (g:ℝ) ≤ exp (x^200)) :
    (↑(q*g):ℝ) ≤ exp (x^201) := by
  rw [Nat.cast_mul]
  apply (mul_le_mul hq hg (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hx,power_step hx (by decide : 200 < 201),
    le_self_pow₀ (by linarith only [hx] : 1 ≤ x) (by decide : (200:ℕ) ≠ 0)]

theorem site_cost (hx : 100 ≤ x) (hq : (q:ℝ) ≤ exp (x^201))
    (hd : ((j+d:ℕ):ℝ) ≤ x) (hμ : 0 < μ) :
    (q:ℝ)^(j+d) * (μ * exp (-(x^250))) < μ * exp (-(x^210)) := by
  have he : (q:ℝ)^(j+d) ≤ exp (x^202) := by
    apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hq _).trans
    rw [← exp_nat_mul,exp_le_exp]
    simpa only [← pow_succ'] using mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ x^201)
  rw [mul_left_comm]
  apply mul_lt_mul_of_pos_left _ hμ
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right he (exp_pos _).le)
  rw [← exp_add,exp_lt_exp]
  linarith only [power_step hx (by decide : 210 < 250),
    pow_le_pow_right₀ (by linarith only [hx] : 1 ≤ x) (by decide : 202 ≤ 210),
    one_le_pow₀ (by linarith only [hx] : 1 ≤ x) (n:=210)]

end DT

lemma Call.combined {p C d : ℕ} {δ w t : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
    (h : Call p C δ w t I f U) : ((I.n+d:ℕ):ℝ) ≤ B p := by
  have h₀ := h.forecast.base 0 0 (Nat.zero_le _) (Nat.zero_le _)
  have h₁ : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ h.target).mpr (by simpa using h.below))
  have h₂ : 0 < gap p := (exp_pos _).trans_le h.forecast.gapLo
  have h₃ : 0 ≤ log (1/gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [h.forecast.gapHi]))
  rw [Nat.cast_add]
  linarith only [h₀,h₁,h₃,Nat.cast_nonneg (α:=ℝ) (vars p I.n 0 0)]

end FourTerm
