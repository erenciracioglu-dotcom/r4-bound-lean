module

public import FourTermBound.DVAffineGap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DD
variable {s : Finset ℤ} {K U d q j h : ℕ} {θ c δ r : ℝ} {z : ℤ}


variable {N : ℕ} {L : ℝ}

def copies (L : ℝ) := ⌈exp (5*L)⌉₊

def tolerance (L : ℝ) (N : ℕ) := exp (6*L) / N

lemma width (hL : 10 ≤ L) :
    2*exp (3*L) ≤ copies L ∧ (copies L:ℝ) ≤ exp (6*L) := by
  have h₀ : 2 ≤ exp L := by linarith only [add_one_le_exp L,hL]
  have h₁ : 1 ≤ exp (5*L) := one_le_exp (by linarith only [hL])
  constructor
  · apply le_trans _ (Nat.le_ceil _)
    apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith only [hL]
  apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
  rw [show 6*L = L+5*L by ring,exp_add]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₀ (exp_pos (5*L)).le]

lemma count (hL : 10 ≤ L)
    (hs : exp (-(3*L)) < (s.card:ℝ) / (band U).card) :
    2*(2*U+1) ≤ copies L*s.card := by
  rw [band_size] at hs
  have he := (lt_div_iff₀ (by positivity)).mp hs
  have ht := mul_le_mul_of_nonneg_left he.le (show 0 ≤ 2*exp (3*L) by positivity)
  rw [← mul_assoc,mul_assoc (2:ℝ),← exp_add,add_neg_cancel,exp_zero,mul_one] at ht
  exact_mod_cast ht.trans (mul_le_mul_of_nonneg_right (width hL).1 (Nat.cast_nonneg _))

lemma small_window (hL : 10 ≤ L) (hN : 0 < N) (hn : 20*L ≤ log N) :
    8*copies L*tolerance L N < 1 := by
  have h : 8 ≤ exp L := by linarith only [add_one_le_exp L,hL]
  rw [tolerance,← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (mul_le_mul h (width hL).2 (Nat.cast_nonneg _) (exp_pos _).le) (exp_pos _).le)
  rw [← exp_add,← exp_add,← lt_log_iff_exp_lt (by positivity)]
  linarith only [hn,hL]

lemma short (hL : 10 ≤ L) (hN : 0 < N) (hn : 20*L ≤ log N) (hu : N ≤ U) :
    copies L < 2*U+1 := by
  have he : (copies L:ℝ) < N := by
    apply lt_of_le_of_lt (width hL).2
    rw [← lt_log_iff_exp_lt (by positivity)]
    linarith only [hn,hL]
  have h : copies L < N := by exact_mod_cast he
  omega

end DD
end FourTerm
