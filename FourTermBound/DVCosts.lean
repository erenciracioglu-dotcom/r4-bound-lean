module

public import FourTermBound.DVScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {p i : ℕ}

lemma p190_le_K (hp : 100 ≤ p) : (p:ℝ)^190 ≤ K p := by
  have h : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  exact (pow_le_pow_right₀ h (by decide : 190 ≤ (10^14:ℕ))).trans
    ((B_le_E hp).trans (E_le_K hp))

lemma P_one (hp : 100 ≤ p) : 1 ≤ P p :=
  le_trans (one_le_pow₀ (by linarith only [E_big hp] : 1 ≤ E p)) (P_bounds hp).1

lemma price_nonneg (p : ℕ) (hp : 100 ≤ p) : 0 ≤ loss p := by
  have h : 1 ≤ K p := by linarith only [K_big hp]
  unfold loss
  positivity

lemma price_upper (hp : 100 ≤ p) : loss p ≤ 3 * K p ^ 13 := by
  have h : 1 ≤ K p := by linarith only [K_big hp]
  have x : (p:ℝ)^190 * K p ^ 10 ≤ K p ^ 13 := by
    apply (mul_le_mul_of_nonneg_right (p190_le_K hp) (by positivity : 0 ≤ K p ^ 10)).trans
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ h (by decide)
  have y : P p ^ 30 ≤ K p ^ 13 :=
    (pow_le_pow_right₀ (P_one hp) (by decide : 30 ≤ 1000)).trans
      ((P_K hp).trans (le_self_pow₀ h (by decide)))
  unfold loss
  linarith only [x,y]

lemma reserve (hp : 100 ≤ p) (hi : i ≤ p^2) :
    K p ^ 14 + (p:ℝ)^190 * K p ^ 10 + (i:ℝ) * loss p ≤ (p:ℝ)^J := by
  have h : 1 ≤ K p := by linarith only [K_big hp]
  have pb : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  have ib : (i:ℝ) ≤ K p := by
    apply le_trans (show (i:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hi)
    exact (pow_le_pow_right₀ pb (by decide : 2 ≤ 190)).trans (p190_le_K hp)
  have x : (p:ℝ)^190 * K p ^ 10 ≤ K p ^ 14 := by
    apply (mul_le_mul_of_nonneg_right (p190_le_K hp) (by positivity : 0 ≤ K p ^ 10)).trans
    rw [mul_comm, ← pow_succ]
    exact pow_le_pow_right₀ h (by decide)
  have z : (i:ℝ) * loss p ≤ 3 * K p ^ 14 := by
    apply (mul_le_mul ib (price_upper hp) (price_nonneg p hp) (zero_le_one.trans h)).trans
    rw [show (14:ℕ) = 13+1 by decide, pow_succ (K p) 13]
    rw [mul_comm (K p) (3 * _), mul_assoc]
  apply le_trans _ (pow_room hp)
  have u : 5 ≤ (K p)^2 := by
    exact le_trans (by linarith only [K_big hp] : 5 ≤ K p) (le_self_pow₀ h (by decide))
  rw [show (16:ℕ) = 14+2 by decide, pow_add]
  linarith only [x,z,mul_le_mul_of_nonneg_left u (by positivity : 0 ≤ (K p)^14)]

lemma width_upper (hp : 100 ≤ p) (hi : i ≤ p^2) {w : ℝ} (_hw : 0 < w)
    (u : -log w ≤ log 100 + (i:ℝ)*widthCost p) :
    budget p w ≤ B p ^ 120000 := by
  have hb := (param_large hp).trans (p_le_B hp)
  have h : 1 ≤ B p := by linarith only [hb]
  have pb : 1 ≤ (p:ℝ) := by linarith only [param_large hp]
  have hu : (i:ℝ) ≤ B p := by
    apply le_trans (show (i:ℝ) ≤ (p:ℝ)^2 by exact_mod_cast hi)
    exact pow_le_pow_right₀ pb (by decide : 2 ≤ (10^14:ℕ))
  have hm : (i:ℝ)*widthCost p ≤ B p ^ 110001 := by
    unfold widthCost
    rw [show (110001:ℕ) = 110000+1 by decide, pow_succ (B p) 110000, mul_comm]
    exact mul_le_mul_of_nonneg_left hu (by positivity)
  have hc : (⌈log (1/w)⌉₊ : ℝ) ≤ B p ^ 110001 + 100 := by
    rw [one_div, log_inv]
    rcases le_or_gt (-log w) 0 with hneg | hpos
    · rw [Nat.ceil_eq_zero.mpr hneg, Nat.cast_zero]
      positivity
    have he := (Nat.ceil_lt_add_one hpos.le).le
    linarith only [he, u, hm, log_le_sub_one_of_pos (show (0:ℝ) < 100 by norm_num)]
  apply le_trans _ (pow_le_pow_right₀ h (by decide : 110002 ≤ 120000))
  have hz := le_self_pow₀ h (by decide : (110001:ℕ) ≠ 0)
  rw [show (110002:ℕ) = 110001+1 by decide, pow_succ (B p) 110001]
  unfold budget
  linarith only [hc,hb,hz, mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ B p ^ 110001)]

end FourTerm
