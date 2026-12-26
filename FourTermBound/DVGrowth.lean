module

public import FourTermBound.DVScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


structure Ready (p : ℕ) (c : ℝ) : Prop where
  large : 100 ≤ p
  pos : 0 < c
  small : c ≤ 1/4
  paid : 1 ≤ (p:ℝ) * log (1+c/20)

variable {p : ℕ} {c : ℝ}

lemma ready_from (hc : 0 < c) (hc' : c ≤ 1/4) :
    ∃ q : ℕ, ∀ p ≥ q, Ready p c := by
  have h : 0 < log (1+c/20) := log_pos (by linarith)
  obtain ⟨q,hq⟩ := exists_nat_gt (1 / log (1+c/20))
  refine ⟨max 100 q, fun p hp => ⟨(le_max_left _ _).trans hp,hc,hc',?_⟩⟩
  apply (div_le_iff₀ h).mp
  exact hq.le.trans (Nat.cast_le.mpr ((le_max_right _ _).trans hp))

lemma Ready.gap_pos (h : Ready p c) : 0 < gap p := by
  have hp : 0 < (p:ℝ) := by linarith only [param_large h.large]
  unfold gap
  positivity

lemma Ready.penalty (h : Ready p c) {d : ℕ} (hd : d ≤ p^12) :
    (1+gap p)^d ≤ 1+c/20 := by
  have hp : 1 ≤ (p:ℝ) := by linarith only [param_large h.large]
  have hpay : (d:ℝ) * gap p ≤ log (1+c/20) := by
    apply le_of_mul_le_mul_left _ (lt_of_lt_of_le zero_lt_one hp)
    apply le_trans _ h.paid
    have h₀ : (p:ℝ) * d ≤ (p:ℝ)^20 := by
      apply le_trans (mul_le_mul_of_nonneg_left
        (by exact_mod_cast hd : (d:ℝ) ≤ (p:ℝ)^12) (zero_le_one.trans hp))
      rw [mul_comm, ← pow_succ]
      exact pow_le_pow_right₀ hp (by decide)
    rw [← mul_assoc,gap,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul]
    exact h₀
  apply le_trans (pow_le_pow_left₀ (add_nonneg zero_le_one h.gap_pos.le)
    (by rw [add_comm]; exact add_one_le_exp _ : 1 + gap p ≤ exp (gap p)) d)
  rw [← exp_nat_mul]
  simpa only [exp_log (by linarith only [h.pos] : (0:ℝ) < 1+c/20)] using exp_monotone hpay

lemma Ready.increase (h : Ready p c) {d : ℕ} (hd : d ≤ p^12) {g : ℝ} (hg : 0 < g) :
    (1+c/2)*g ≤ growth c g d p := by
  have hc := h.pos
  have hgap := h.gap_pos
  unfold growth
  rw [le_div_iff₀ (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_left (h.penalty hd) (by positivity))
  have x : (1+c/2)*(1+c/20) ≤ (1+c)*(1-c/20) := by
    nlinarith only [hc, mul_le_mul_of_nonneg_left h.small hc.le]
  linarith only [mul_le_mul_of_nonneg_right x hg.le]

lemma Ready.enough (h : Ready p c) :
    (p:ℝ) ≤ ((p^2:ℕ) : ℝ) * log (1+c/2) := by
  have hc := h.pos
  have h₁ := log_le_log (by positivity : 0 < 1+c/20) (by linarith : 1+c/20 ≤ 1+c/2)
  have h₂ := h.paid.trans (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg p))
  rw [Nat.cast_pow,sq,mul_assoc]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg p)

end FourTerm
