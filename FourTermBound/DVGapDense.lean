module

public import FourTermBound.DVGapScale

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


lemma gap_charge (hL : 10 ≤ L) :
    5*(copies L:ℝ)^2 * exp (6*L) ≤ exp (20*L) := by
  have hh : 5 ≤ exp L := by linarith only [add_one_le_exp L,hL]
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul hh (pow_le_pow_left₀ (Nat.cast_nonneg _) (width hL).2 2)
      (by positivity) (exp_pos _).le) (exp_pos _).le).trans
  rw [sq,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hL]

lemma divide_error (hp : 0 < q) (θ : ℝ) (z : ℤ) :
    |θ-z/q| ≤ |q*θ-z| := by
  have hq : (1:ℝ) ≤ q := by exact_mod_cast hp
  nth_rw 1 [show θ-z/q = (q*θ-z)/q by field_simp]
  rw [abs_div,Nat.abs_cast]
  exact div_le_self (abs_nonneg _) hq

theorem dense {p : ℕ} (hL : 10 ≤ L) (hN : 0 < N) (hn : 20*L ≤ log N)
    (hu : N ≤ U) (hp : 0 < p) (hb : (p:ℝ) ≤ exp L)
    (hs : s ⊆ band U) (hc : exp (-(3*L)) < (s.card:ℝ) / (band U).card)
    (he : Near s (p*θ) c (tolerance L N)) :
    ∃ q : ℕ, 0 < q ∧ (q:ℝ) ≤ exp (7*L) ∧
      ∃ z : ℤ, (U:ℝ)*N*|θ-z/q| ≤ exp (20*L) := by
  obtain ⟨k,hk,hk',z,hz⟩ := gap he hs (short hL hN hn hu) (count hL hc)
    (by unfold tolerance; positivity) (small_window hL hN hn)
  refine ⟨k*p,Nat.mul_pos hk hp,?_,z,?_⟩
  · rw [Nat.cast_mul,show 7*L = 6*L+L by ring,exp_add]
    exact mul_le_mul ((Nat.cast_le.mpr hk').trans (width hL).2) hb
      (Nat.cast_nonneg _) (exp_pos _).le
  apply (mul_le_mul_of_nonneg_left (divide_error (Nat.mul_pos hk hp) θ z)
    (by positivity : 0 ≤ (U:ℝ)*N)).trans
  rw [Nat.cast_mul,mul_assoc (k:ℝ),mul_right_comm]
  have hh := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_right (by linarith only [Nat.cast_nonneg (α:=ℝ) U] :
      (U:ℝ) ≤ 2*U+1) (abs_nonneg _)).trans hz) (Nat.cast_nonneg (α:=ℝ) N)
  rw [tolerance,← mul_div_assoc,div_mul_cancel₀ _ (by positivity)] at hh
  exact hh.trans (gap_charge hL)

end DD
end FourTerm
