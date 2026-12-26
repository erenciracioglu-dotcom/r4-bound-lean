module

public import FourTermBound.DVPrimeMotion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {x : ℝ} {a r p e b : ℕ}

lemma star_limit (hx : 100 ≤ x) (ha : a ≤ r) (hr : (r:ℝ) ≤ x^3) :
    (Sstar a r:ℝ)^8 ≤ x^120 := by
  have h₀ : 1 ≤ x := by linarith only [hx]
  have he : 256 ≤ x^2 := by nlinarith only [hx]
  have ht : (Sstar a r:ℝ) ≤ x^14 := by
    have ha' := (Nat.cast_le.mpr ha).trans hr
    simp only [Sstar,Dprime,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    apply le_trans (b:=x^3*x^3*(x^2*(x^3)^2))
    · gcongr
    · exact le_of_eq (by ring)
  apply (pow_le_pow_left₀ (by positivity) ht 8).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ h₀ (by decide)

def quarter (r : ℕ) := 64*r^2

lemma quarter_size (ha : 0 < a) (hr : a ≤ r) : a+3 ≤ quarter r := by
  have he : r ≤ r^2 := le_self_pow₀ (by omega) (by decide)
  unfold quarter
  omega

lemma times_four (r : ℕ) : 4*quarter r = Dprime r := by
  unfold quarter Dprime
  ring

lemma tail_charge {u P : ℝ} (hu : 0 ≤ u) (hP : 1 ≤ P) (ha : 0 < a) (hr : a ≤ r)
    (hS : (Sstar a r:ℝ)^8 ≤ P)
    (ht : P^(2*quarter r) * u ≤ (Sstar a r:ℝ)^(2*Dprime r)) :
    P^(a+1) * u ≤ (P^2)⁻¹ := by
  have hp := zero_lt_one.trans_le hP
  have he : (Sstar a r:ℝ)^(2*Dprime r) ≤ P^quarter r := by
    rw [← times_four,show 2*(4*quarter r) = 8*quarter r by omega,pow_mul]
    exact pow_le_pow_left₀ (by positivity) hS _
  have ht' : P^quarter r * u ≤ 1 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < P^quarter r)
    rw [← mul_assoc,← pow_add,← two_mul,mul_one]
    exact ht.trans he
  rw [← one_div,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP (quarter_size ha hr)) hu).trans ht'

lemma geometric (hp : p.Prime) (e : ℕ) :
    (∑ b ∈ range e, (((p:ℝ)^(b+1))^2)⁻¹) ≤ 2/(p:ℝ)^2 := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hn : 0 < (p:ℝ)^2 := by positivity
  induction e with
  | zero => rw [range_zero,sum_empty]; positivity
  | succ e ih =>
    rw [sum_range_succ']
    simp_rw [show ∀ b : ℕ, (((p:ℝ)^(b+1+1))^2)⁻¹ =
      ((p:ℝ)^2)⁻¹ * (((p:ℝ)^(b+1))^2)⁻¹ from
      fun b => by rw [pow_succ' _ (b+1),mul_pow,mul_inv]]
    rw [← mul_sum,zero_add,pow_one]
    apply (add_le_add (mul_le_mul_of_nonneg_left ih (by positivity)) le_rfl).trans
    have hh : 2/(p:ℝ)^2 ≤ 1 := (div_le_one hn).mpr (by nlinarith)
    calc
      _ ≤ ((p:ℝ)^2)⁻¹ + ((p:ℝ)^2)⁻¹ := add_le_add (mul_le_of_le_one_right (by positivity) hh) le_rfl
      _ = _ := by rw [← two_mul,div_eq_mul_inv]

end DQ
end FourTerm
