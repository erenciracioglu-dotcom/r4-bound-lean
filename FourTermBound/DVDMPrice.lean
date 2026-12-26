module

public import FourTermBound.DVDMProduct
public import FourTermBound.DVSpatialCosts

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
attribute [local irreducible] K E B P T
variable {p C d : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}

def measureLip (p : ℕ) := exp (5 * E p)

lemma dm_power {j : ℕ} (hb : 100 ≤ B p) (hj : j ≤ 10^25) : B p ^ j ≤ E p := by
  rw [E]
  exact pow_le_pow_right₀ (by linarith only [hb]) hj

lemma dm_size (hb : 100 ≤ B p) : B p ≤ E p := by
  simpa only [pow_one] using dm_power (j:=1) hb (by decide)

lemma dm_long (hb : 100 ≤ B p) : 100 ≤ E p := hb.trans (dm_size hb)

lemma Call.quality (h : Call p C δ w t I f U) : DM.Quality U ((E p)^2) := by
  have he := dm_long h.forecast.large
  have h₁ : 1 ≤ E p := by linarith only [he]
  have h₂ := le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)
  refine ⟨he.trans h₂,h.dimension.trans ((dm_size h.forecast.large).trans h₂),K p,?_,
    h.long,h.ranked⟩
  rw [K,← pow_mul]
  exact pow_le_pow_right₀ h₁ (by decide)

lemma Call.width_cost (h : Call p C δ w t I f U) :
    exp (-(5*E p)) ≤ chartWidth (B p) w := by
  have hu : 1 ≤ budget p w := by
    linarith only [budget_ge p w,h.forecast.large]
  have hv := (le_self_pow₀ hu (by decide : (200000:ℕ) ≠ 0)).trans h.late.dr
  have hw := h.late.budget
  rw [one_div,log_inv] at hw
  rw [chartWidth,← exp_log h.width,← exp_add,exp_le_exp]
  linarith only [hw,hv,dm_size h.forecast.large,h.forecast.large]

lemma Call.dm_prices (h : Call p C δ w t I f U) :
    DM.Prices d I.n (chartWidth (B p) w) (measureLip p) (E p^2) := by
  have hb := h.forecast.large
  have he := dm_long hb
  have hl : 1 ≤ measureLip p := one_le_exp (by linarith only [he])
  have hv := h.width_cost
  have hh := power_step he (by decide : 1 < 2)
  rw [pow_one] at hh
  refine ⟨(exp_pos _).trans_le hv,?_,?_,hl,?_⟩
  · exact (mul_le_of_le_one_left h.width.le
      (exp_le_one_iff.mpr (by linarith only [hb]))).trans h.narrow
  · linarith only [h.capacity,h.dimension,dm_size hb,hh,he]
  have h₁ : measureLip p / chartWidth (B p) w ≤ exp (10*E p) := by
    apply (div_le_div_of_nonneg_left (zero_le_one.trans hl) (exp_pos _) hv).trans
    rw [measureLip,← exp_sub,exp_le_exp]
    linarith only
  have h₂ : measureLip p * 4 ≤ exp (10*E p) := by
    rw [measureLip,show 10*E p = 5*E p + 5*E p by ring,exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (5*E p),he]) (exp_pos _).le
  apply (add_le_add h₁ h₂).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hh,he]

end FourTerm
