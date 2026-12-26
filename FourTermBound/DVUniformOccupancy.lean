module

public import FourTermBound.DVAreaBound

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

lemma area_scale {x : ℝ} (hx : 100 ≤ x) (hd : (d:ℝ) ≤ x) :
    (11*exp (x^3))^d + 1 ≤ exp (x^5) := by
  have h1 : 1 ≤ x := by linarith
  have h2 : 11 ≤ exp (x^3) := by
    linarith only [hx,le_self_pow₀ h1 (by decide : (3:ℕ) ≠ 0),add_one_le_exp (x^3)]
  have h3 : (11*exp (x^3))^d ≤ exp (2*x^4) := by
    apply le_trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) d)
    rw [← exp_add,← exp_nat_mul,exp_le_exp]
    apply (mul_le_mul_of_nonneg_right hd (by positivity)).trans
    exact le_of_eq (by ring)
  have hp : 1 ≤ exp (2*x^4) := one_le_exp (by positivity)
  apply (add_le_add h3 hp).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [one_le_pow₀ h1 (n:=4),power_step hx (by decide : 4 < 5)]

include call

lemma charge_le {μ : ℝ} (hμ : exp (-(budget p w^6)) ≤ μ) : siteLoss p ≤ μ := by
  have h : 1 ≤ budget p w := by
    linarith only [budget_ge p w,call.forecast.large]
  have hl := (le_self_pow₀ h (by decide : (200000:ℕ) ≠ 0)).trans call.late.dr
  exact (exp_monotone (neg_le_neg (pow_le_pow_left₀ (zero_le_one.trans h) hl 6))).trans hμ

theorem uniform (h : Bounds D σ (chartWidth (B p) w) (exp (B p^3)))
    (hm : M.det ≠ 0) (hd : Fintype.card γ + Fintype.card χ = d)
    (hμ : exp (-(budget p w^6)) ≤ volumeFactor M σ) (hc : U.W.mem c) :
    occupancy U c (chartWidth (B p) w) ≤ volumeFactor M σ * exp (B p^5) := by
  apply (translated_bound call h hm hc).trans
  rw [hd]
  apply (add_le_add le_rfl (charge_le call hμ)).trans
  rw [← mul_add_one]
  exact mul_le_mul_of_nonneg_left (area_scale call.forecast.large call.capacity)
    ((exp_pos _).le.trans hμ)

end DL.Packing
end FourTerm
