module

public import FourTermBound.DVLabel

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B T P
namespace DT
variable {x μ w : ℝ} {p d m k : ℕ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} (Y : Label O)

theorem Label.scale_bound (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) :
    0 ≤ Y.scale ∧ Y.scale ≤ exp (B p^82) := by
  have hp : 0 < radius (B p) := exp_pos _
  have ht := Y.det_cap.1
  have hm := factor_pos (fun i => (O.small i).1)
  have hx' : 1 ≤ B p := by linarith only [hx]
  have h₀ := O.dims
  have h₁ := (Nat.cast_le.mpr (by omega : O.a ≤ d)).trans hd
  have hr : (radius (B p))⁻¹ = exp (B p^80) := by rw [radius,exp_neg,inv_inv]
  unfold Label.scale
  refine ⟨by positivity,?_⟩
  apply (mul_le_mul (mul_le_mul Y.det_cap.2 (price_pow (by positivity) hr.le h₁ (by positivity))
    (by positivity) (exp_pos _).le) (O.mass_price hd) hm.le (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp,← pow_succ',mul_left_comm (B p) 10,← sq]
  change B p^13 + B p^81 + 10*B p^2 ≤ B p^82
  linarith only [power_step hx (by decide : 81 < 82),
    pow_le_pow_right₀ hx' (by decide : 2 ≤ 81),pow_le_pow_right₀ hx' (by decide : 13 ≤ 81),
    one_le_pow₀ hx' (n:=81)]

theorem mod_error_budget (hx : 100 ≤ x) (hμ : 0 < μ) :
    exp (x^82) * DQ.tail x * exp (2*x^3) * (μ*exp (x^5)) ≤ threshold x μ / 100 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),threshold,mul_left_comm _ μ,mul_assoc μ]
  apply mul_le_mul_of_nonneg_left _ hμ.le
  apply (mul_le_mul_of_nonneg_left (show 100 ≤ exp 99 by linarith only [add_one_le_exp 99])
    (by unfold DQ.tail; positivity)).trans
  have h₀ : 1 ≤ x := by linarith only [hx]
  simp only [DQ.tail,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 82 < 200),
    pow_le_pow_right₀ h₀ (by decide : 3 ≤ 82),pow_le_pow_right₀ h₀ (by decide : 5 ≤ 82),
    le_self_pow₀ h₀ (by decide : (82:ℕ) ≠ 0),hx]

end DT
end FourTerm
