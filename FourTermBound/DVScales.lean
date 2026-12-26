module

public import FourTermBound.DVBox

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 4000

/-- Exponent denominator in the final statement. -/
def J : ℕ := 10^44

def gap (p : ℕ) : ℝ := ((p:ℝ)^20)⁻¹
def B (p : ℕ) : ℝ := (p:ℝ)^(10^14 : ℕ)
def E (p : ℕ) : ℝ := (B p)^(10^25 : ℕ)
def T (p : ℕ) : ℕ := ⌈exp ((E p)^3)⌉₊
def P (p : ℕ) : ℝ := log (T p : ℝ)
def K (p : ℕ) : ℝ := (E p)^5000
def widthCost (p : ℕ) : ℝ := (B p)^110000
def loss (p : ℕ) : ℝ := (p:ℝ)^190 * (K p)^10 + (K p)^13 + (P p)^30

def budget (p : ℕ) (w : ℝ) : ℝ := B p + (⌈log (1/w)⌉₊ : ℝ)
def returnScale (b : ℝ) : ℝ := b^(10^6 : ℕ)
def modulusLimit (b : ℝ) : ℕ := ⌈exp (returnScale b ^ (10^12 : ℕ))⌉₊

def growth (c g : ℝ) (d p : ℕ) : ℝ :=
  (1+c)*((1-c/20)*g)/(1+gap p)^d

lemma ceil_log {x : ℝ} (hx : 1 ≤ x) :
    x ≤ log (⌈exp x⌉₊ : ℝ) ∧ log (⌈exp x⌉₊ : ℝ) ≤ x+1 := by
  have hlo := Nat.le_ceil (exp x)
  constructor
  · simpa only [log_exp] using log_le_log (exp_pos x) hlo
  · rw [log_le_iff_le_exp ((exp_pos x).trans_le hlo), exp_add]
    have h₁ : 1 ≤ exp x := one_le_exp (by linarith)
    have h₂ : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
    apply (Nat.ceil_lt_add_one (exp_pos x).le).le.trans
    nlinarith

lemma param_large {p : ℕ} (hp : 100 ≤ p) : (100:ℝ) ≤ p := by exact_mod_cast hp

lemma p_le_B {p : ℕ} (hp : 100 ≤ p) : (p:ℝ) ≤ B p :=
  le_self_pow₀ (by linarith only [param_large hp]) (by decide)

lemma B_le_E {p : ℕ} (hp : 100 ≤ p) : B p ≤ E p :=
  le_self_pow₀ (by linarith only [param_large hp,p_le_B hp]) (by decide)

lemma E_le_K {p : ℕ} (hp : 100 ≤ p) : E p ≤ K p :=
  le_self_pow₀ (by linarith only [param_large hp,p_le_B hp,B_le_E hp]) (by decide)

lemma E_big {p : ℕ} (hp : 100 ≤ p) : 100 ≤ E p :=
  (param_large hp).trans ((p_le_B hp).trans (B_le_E hp))

lemma K_big {p : ℕ} (hp : 100 ≤ p) : 100 ≤ K p :=
  (E_big hp).trans (E_le_K hp)

lemma pow_room {p : ℕ} (hp : 100 ≤ p) : (K p)^16 ≤ (p:ℝ)^J := by
  unfold K E B J
  rw [← pow_mul, ← pow_mul, ← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [param_large hp]) (by decide)

lemma P_bounds {p : ℕ} (hp : 100 ≤ p) : (E p)^2 ≤ P p ∧ P p ≤ (E p)^4 := by
  have h : 1 ≤ E p := by linarith only [E_big hp]
  have h₃ : 1 ≤ (E p)^3 := one_le_pow₀ h
  have e := ceil_log h₃
  refine ⟨(pow_le_pow_right₀ h (by decide : 2 ≤ 3)).trans e.1,e.2.trans ?_⟩
  rw [show (4:ℕ) = 3+1 by decide, pow_succ (E p) 3]
  nlinarith only [h₃, mul_le_mul_of_nonneg_left (E_big hp) (show 0 ≤ (E p)^3 by linarith)]

lemma P_K {p : ℕ} (hp : 100 ≤ p) : P p ^ 1000 ≤ K p := by
  have h : 1 ≤ E p := by linarith only [E_big hp]
  have u : 0 ≤ P p := (sq_nonneg _).trans (P_bounds hp).1
  apply (pow_le_pow_left₀ u (P_bounds hp).2 1000).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ h (by decide : 4*1000 ≤ 5000)

end FourTerm
