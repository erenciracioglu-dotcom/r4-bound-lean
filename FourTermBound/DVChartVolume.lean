module

public import FourTermBound.DVCoverAll
public import FourTermBound.DVUniformOccupancy

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Packing
open MeasureTheory Grid Local DT Smoothing
attribute [local irreducible] K E B P T rank
variable {p C d : ℕ} {w t δ : ℝ} {I : Box} {f : Pt I.n → ℝ} {U : Fiber I d}
  (call : Call p C δ w t I f U)

open FiberSum FiberSum.Cover
open scoped ENNReal
variable {γ χ : Type} [Fintype γ] [DecidableEq γ] [Fintype χ] {M : Matrix γ γ ℝ}
  {S : RealAxes U.W γ} {v R : ℝ} {D : Code S M χ} {σ : χ → ℝ} {c : Vec d}

include call

lemma volume_cost :
    (11*(exp (B p^3)/chartWidth (B p) w))^d ≤ exp (budget p w^6) := by
  have hb := call.forecast.large
  have hc := budget_ge p w
  have hd : 100 ≤ budget p w := hb.trans hc
  have ht := call.late.budget
  rw [one_div,log_inv] at ht
  have hv : 0 < chartWidth (B p) w := call.dm_prices.hv
  have h₁ : 11 ≤ exp (budget p w) := by linarith only [hd,add_one_le_exp (budget p w)]
  have h₂ : 11*(exp (B p^3)/chartWidth (B p) w) ≤ exp (7*budget p w^3) := by
    apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
    have hj : chartWidth (B p) w = exp (-(4*B p)+log w) := by
      rw [chartWidth,exp_add,exp_log call.width]
    rw [hj,← exp_sub,← exp_add,exp_le_exp]
    linarith only [hb,hc,ht,pow_le_pow_left₀ (by linarith only [hb]) hc 3,
      le_self_pow₀ (show 1 ≤ budget p w by linarith only [hd]) (by decide : (3:ℕ) ≠ 0)]
  apply (pow_le_pow_left₀ (by positivity) h₂ d).trans
  rw [← exp_nat_mul,exp_le_exp]
  apply (mul_le_mul_of_nonneg_right (call.capacity.trans hc)
    (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [hd]) _))).trans
  rw [show budget p w * (7*budget p w^3) = 7*budget p w^4 by ring]
  linarith only [power_step hd (by decide : 4 < 6),show 0 ≤ budget p w^4 by positivity]

theorem lower (h : Bounds D σ (chartWidth (B p) w) (exp (B p^3)))
    (hm : M.det ≠ 0) (hd : Fintype.card γ + Fintype.card χ = d) :
    exp (-(budget p w^6)) ≤ volumeFactor M σ := by
  have hh := cover_lower h (call.dm_prices.small.trans (by norm_num)) hm
  rw [hd] at hh
  have hv : 0 ≤ volumeFactor M σ := mul_nonneg (by positivity)
    (prod_nonneg fun i _ => zero_le_one.trans (h.scales i))
  rw [exp_neg,← one_div,div_le_iff₀ (exp_pos _)]
  exact hh.trans (mul_le_mul_of_nonneg_left (volume_cost call) hv)

theorem prepared (h : Bounds D σ (chartWidth (B p) w) (exp (B p^3)))
    (hm : M.det ≠ 0) (hd : Fintype.card γ + Fintype.card χ = d) :
    exp (-(budget p w^6)) ≤ volumeFactor M σ ∧
    exp (-P p/2) ≤ volumeFactor M σ ∧
    ∀ c, U.W.mem c → occupancy U c (chartWidth (B p) w) ≤ volumeFactor M σ * exp (B p^5) := by
  have hμ := lower call h hm hd
  refine ⟨hμ,?_,fun c => uniform call h hm hd hμ⟩
  have hb := dm_long call.forecast.large
  have hc : 1 ≤ budget p w := by linarith only [budget_ge p w,call.forecast.large]
  have hE := (pow_le_pow_right₀ hc (by decide : 6 ≤ 200000)).trans call.late.dr
  apply le_trans _ hμ
  rw [exp_le_exp]
  have hs := power_step hb (by decide : 1 < 2)
  rw [pow_one] at hs
  linarith only [hs,hb,hE,call.late.size.1]

end DL.Packing
end FourTerm
