module

public import FourTermBound.DVScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {p : ℕ} {w b : ℝ}

lemma B_big (hp : 100 ≤ p) : 100 ≤ B p :=
  (param_large hp).trans (p_le_B hp)

lemma budget_ge (p : ℕ) (w : ℝ) : B p ≤ budget p w :=
  le_add_of_nonneg_right (Nat.cast_nonneg _)

lemma budget_width (p : ℕ) (w : ℝ) : B p + log (1/w) ≤ budget p w :=
  add_le_add le_rfl (Nat.le_ceil _)

lemma budget_small (hp : 100 ≤ p) (hb : b ≤ B p ^ 120000) (h : 1 ≤ b) :
    returnScale b ^ (10^13:ℕ) ≤ E p := by
  unfold returnScale E
  rw [← pow_mul]
  apply le_trans (pow_le_pow_left₀ (zero_le_one.trans h) hb _)
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [B_big hp]) (by decide)

lemma late_lower (hb : 1 ≤ b) (h : returnScale b ^ (10^13:ℕ) ≤ E p) :
    b^200000 ≤ E p := by
  unfold returnScale at h
  rw [← pow_mul] at h
  exact (pow_le_pow_right₀ hb (by decide)).trans h

lemma late_prep (hp : 100 ≤ p) (hb : 1 ≤ b) (h : returnScale b ^ (10^13:ℕ) ≤ E p) :
    b^30 ≤ K p :=
  (pow_le_pow_right₀ hb (by decide : 30 ≤ 200000)).trans
    ((late_lower hb h).trans (E_le_K hp))

lemma modulus_lower (hb : 1 ≤ b) : exp (b^60000) ≤ (modulusLimit b : ℝ) := by
  unfold modulusLimit returnScale
  apply le_trans _ (Nat.le_ceil _)
  rw [← pow_mul]
  exact exp_monotone (pow_le_pow_right₀ hb (by decide))

lemma modulus_upper (hp : 100 ≤ p) (hb : 1 ≤ b)
    (h : returnScale b ^ (10^13:ℕ) ≤ E p) : modulusLimit b ^ 8 ≤ T p := by
  have hr : 1 ≤ returnScale b := one_le_pow₀ hb
  have he : 1 ≤ E p := by linarith only [E_big hp]
  have e : returnScale b ^ (10^12:ℕ) ≤ E p :=
    (pow_le_pow_right₀ hr (by decide)).trans h
  have z : log (modulusLimit b : ℝ) ≤ E p + 1 :=
    (ceil_log (one_le_pow₀ hr)).2.trans (add_le_add e le_rfl)
  have ht : 0 < (T p : ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have hz : 0 < (modulusLimit b : ℝ) := (exp_pos _).trans_le (Nat.le_ceil _)
  have g : (modulusLimit b : ℝ)^8 ≤ (T p:ℝ) := by
    rw [← log_le_log_iff (by positivity) ht,Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    apply le_trans _ (P_bounds hp).1
    nlinarith only [he,z,mul_le_mul_of_nonneg_right (E_big hp) (zero_le_one.trans he)]
  exact_mod_cast g

def sigma (p : ℕ) : ℝ := exp (-E p)

lemma sigma_log (p : ℕ) : log (1/sigma p) = E p := by
  simp [sigma, one_div]

lemma late_sample (hp : 100 ≤ p) (hw : 0 < w) (hw' : w ≤ 1/100)
    (h : budget p w ≤ B p ^ 120000) :
    (B p + log (1/w))^20 ≤ log (1/sigma p) := by
  have hi : 0 ≤ log (1/w) := log_nonneg ((le_div_iff₀ hw).mpr (by linarith only [hw']))
  have hb : 1 ≤ budget p w := by linarith only [B_big hp, budget_ge p w]
  rw [sigma_log]
  exact (pow_le_pow_left₀ (by linarith only [hi,B_big hp]) (budget_width p w) _).trans
    ((pow_le_pow_right₀ hb (by decide : 20 ≤ 200000)).trans
      (late_lower hb (budget_small hp h hb)))

lemma K_min (hp : 100 ≤ p) : K p ^ 2 ≤ K p ^ 10 :=
  pow_le_pow_right₀ (by linarith only [K_big hp]) (by decide)

lemma width_exp {p : ℕ} (hp : 100 ≤ p) (hw : 0 < w) :
    exp (-budget p w) ≤ w := by
  rw [← log_le_log_iff (exp_pos _) hw, log_exp]
  have h := budget_width p w
  rw [one_div, log_inv] at h
  linarith only [B_big hp,h]

lemma gap_exp (hp : 100 ≤ p) : exp (-B p) ≤ gap p ∧ gap p ≤ 1/4 := by
  have a : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  have h : (p:ℝ)^20 ≤ B p := pow_le_pow_right₀ a (by decide : 20 ≤ (10^14:ℕ))
  have l : 4 ≤ (p:ℝ)^20 :=
    le_trans (by linarith only [param_large hp] : (4:ℝ) ≤ (p:ℝ)) (le_self_pow₀ a (by decide))
  unfold gap
  rw [exp_neg, one_div]
  have h' : B p ≤ exp (B p) := by linarith only [add_one_le_exp (B p)]
  exact ⟨inv_anti₀ (by positivity) (h.trans h'), inv_anti₀ (by norm_num) l⟩

end FourTerm
