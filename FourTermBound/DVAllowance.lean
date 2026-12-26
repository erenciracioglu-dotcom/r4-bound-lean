module

public import FourTermBound.DVReserve

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing
variable {α β : Type} {x y μ M : ℝ}

theorem small_budget (hx : 100 ≤ x) (hy : x^100002 ≤ y) (hm : M ≤ exp (x^100001))
    (hμ : exp (-y/2) ≤ μ) :
    M * exp (-y) + smallCost x * (μ * exp (x^5)) < μ * exp (-(x^250)) := by
  have h₀ : 1 ≤ x := by linarith only [hx]
  have h₁ : 0 < μ := (exp_pos _).trans_le hμ
  have hh : 1 ≤ x^250 := one_le_pow₀ h₀
  have h₂ := pow_le_pow_right₀ h₀ (by decide : 5 ≤ 250)
  have h₃ := pow_le_pow_right₀ h₀ (by decide : 250 ≤ 253)
  have h₄ := pow_le_pow_right₀ h₀ (by decide : 253 ≤ 100001)
  let r := exp (-(x^250) - 3)
  have hm' : M * exp (-y) ≤ μ * r := by
    apply le_trans (mul_le_mul_of_nonneg_right hm (exp_pos _).le)
    apply le_trans _ (mul_le_mul_of_nonneg_right hμ (show 0 ≤ r from (exp_pos _).le))
    unfold r
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [hh,h₃,h₄,power_step hx (by decide : 100001 < 100002),hy]
  have ha : exp (x^253) * allowance x * exp (x^5) ≤ r := by
    rw [allowance,← exp_add,← exp_add]
    apply exp_monotone
    linarith only [hh,h₂,h₃,power_step hx (by decide : 253 < 260)]
  have hb : exp (x^100001) * reserve x * exp (x^5) ≤ r := by
    rw [reserve,← exp_add,← exp_add]
    apply exp_monotone
    linarith only [hh,h₂,h₃,h₄,power_step hx (by decide : 100001 < 100005)]
  have hc : 3*r < exp (-(x^250)) := by
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (show 3 < exp 3 by linarith only [add_one_le_exp 3]) (show 0 < r from exp_pos _))
    unfold r
    rw [← exp_add]
    exact exp_monotone (by linarith only)
  unfold smallCost
  linarith only [hm',mul_le_mul_of_nonneg_left ha h₁.le,mul_le_mul_of_nonneg_left hb h₁.le,
    mul_lt_mul_of_pos_left hc h₁]

theorem select_small {s : Finset α} {t : Finset β}
    {score count : α → ℝ} {adjusted : β → α → ℝ}
    (ht : t.Nonempty) (hx : 100 ≤ x) (hy : x^100002 ≤ y) (hμ : exp (-y/2) ≤ μ)
    (hp : 0 < M) (hm : M ≤ exp (x^100001))
    (hc : avg s count ≤ μ * exp (x^5))
    (ha : μ * exp (-(x^250)) ≤ avg s score)
    (he : ∀ i ∈ s, score i ≤ M * avg t (fun u => adjusted u i) + smallCost x * count i) :
    ∃ u ∈ t, exp (-y) < avg s (adjusted u) := by
  have h := avg.mono he
  rw [avg.add,avg.mul,avg.mul,avg.commute] at h
  have hr : 0 ≤ smallCost x := by unfold smallCost allowance reserve; positivity
  have hi : M*exp (-y) < M*avg t (fun u => avg s (adjusted u)) := by
    linarith only [h,ha,small_budget hx hy hm hμ,mul_le_mul_of_nonneg_left hc hr]
  exact avg.select (lt_of_mul_lt_mul_left hi hp.le) ht

end Smoothing
end FourTerm
