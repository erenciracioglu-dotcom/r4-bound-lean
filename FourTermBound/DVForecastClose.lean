module

public import FourTermBound.DVProbeRule

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

lemma real_error_budget {x μ : ℝ} (hx : 100 ≤ x) (hμ : 0 < μ) :
    loadPrice x * (exp (2*x^3) * (μ*exp (-(x^18)))) ≤ threshold x μ / 100 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 100),threshold,mul_left_comm (exp (2*x^3)) μ,
    mul_left_comm _ μ,mul_assoc μ]
  apply mul_le_mul_of_nonneg_left _ hμ.le
  apply (mul_le_mul_of_nonneg_left (show 100 ≤ exp 99 by linarith only [add_one_le_exp 99])
    (by unfold loadPrice; positivity)).trans
  have h₀ : 1 ≤ x := by linarith only [hx]
  simp only [loadPrice,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 12 < 18),
    pow_le_pow_right₀ h₀ (by decide : 2 ≤ 12),pow_le_pow_right₀ h₀ (by decide : 3 ≤ 12),
    pow_le_pow_right₀ h₀ (by decide : 5 ≤ 12),le_self_pow₀ h₀ (by decide : (12:ℕ) ≠ 0),hx]

theorem forecast_close (ha : DQ.Suitable M.D (B p) (rank p))
    (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    {G H : Probe M} {E : Pt I.n → ℝ} (he : ∀ i ∈ I.sites, 0 ≤ E i) (hc : Close M G H E)
    (hb : avg I.sites E ≤ S.μ * exp (-(B p^18))) :
    |forecast M f G - forecast M f H| ≤ threshold (B p) S.μ / 100 := by
  rw [forecast,forecast]
  apply (mean.close I.sites S.J S.V (observe_close ha hx hd hf he hc)).trans
  rw [mean.mul]
  apply le_trans _ (real_error_budget hx S.μ_pos)
  exact mul_le_mul_of_nonneg_left ((S.paid hx hd he).trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)) (by unfold loadPrice; positivity)

theorem real_to_mod (ha : DQ.Suitable M.D (B p) (rank p))
    (hx : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) (hf : ∀ i ∈ I.sites, |f i| ≤ 1)
    {G : Probe M} (hg : threshold (B p) S.μ / 5 ≤ forecast M f G)
    {α : Type} (Q : Rule α) (Y : α → Label O)
    {E : Pt I.n → ℝ} (he : ∀ i ∈ I.sites, 0 ≤ E i)
    (hc : Close M G (blend M Q (fun z => (Y z).fiber M)) E)
    (hb : avg I.sites E ≤ S.μ * exp (-(B p^18))) : BeforeMod M f := by
  refine ⟨hf,α,Q,Y,?_⟩
  rw [← forecast_rule]
  have ht := forecast_close ha hx hd hf he hc hb
  linarith only [hg,(abs_le.mp ht).2,threshold_pos S]

end DT
end FourTerm
