module

public import FourTermBound.DVRandomLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

variable {p z : ℕ}

lemma inv_square {x : ℝ} (hx : 2 ≤ x) :
    1/x^2 ≤ 1/(x-1)-1/x := by
  have hx' : 0 < x-1 := by linarith
  have hi : 0 < x := by linarith
  field_simp
  linarith

def primes (z : ℕ) := (Icc 2 z).filter Nat.Prime

lemma square_sum (hz : 2 ≤ z) :
    ∑ q ∈ primes z, 1/(q:ℝ)^2 ≤ 1 := by
  apply (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans
  let f (q : ℕ) : ℝ := -(1/((q:ℝ)-1))
  have he (q : ℕ) (hq : q ∈ Icc 2 z) : 1/(q:ℝ)^2 ≤ f (q+1)-f q := by
    simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,neg_sub_neg]
    exact inv_square (by exact_mod_cast (mem_Icc.mp hq).1)
  apply (sum_le_sum he).trans
  rw [← Ico_succ_right_eq_Icc,show Order.succ z = z+1 from rfl,sum_Ico_sub _ (by omega)]
  simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right,Nat.cast_ofNat]
  have hz' : 0 ≤ 1/(z:ℝ) := by positivity
  linarith only [hz']

def price (p q : ℕ) := exp (-((p:ℝ)^2))/4/(q:ℝ)^2

lemma prices (p : ℕ) (hz : 2 ≤ z) :
    ∑ q ∈ primes z, (price p q + price p q + (price p q + price p q)) ≤
      exp (-((p:ℝ)^2)) := by
  apply le_trans _ (mul_le_of_le_one_right (exp_pos _).le (square_sum hz))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  unfold price
  exact le_of_eq (by ring)

lemma one_exp : exp 1 ≤ (2:ℝ)^2 := by
  have h := Real.exp_bound_div_one_sub_of_interval (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)
  rw [show (1:ℝ) = 1/2+1/2 by norm_num,exp_add,← sq]
  exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [h]) _

lemma power_price (hq : 2 ≤ q) (h : n+2*p^2+4 ≤ l) :
    (q:ℝ)^n/(q:ℝ)^l ≤ price p q := by
  have hq' : 2 ≤ (q:ℝ) := by exact_mod_cast hq
  have hh : 1 ≤ (q:ℝ) := by linarith
  have he : exp ((p:ℝ)^2) ≤ (q:ℝ)^(2*p^2) := by
    rw [← Nat.cast_pow,← mul_one (↑(p^2):ℝ),exp_nat_mul,pow_mul]
    exact pow_le_pow_left₀ (exp_pos _).le
      (one_exp.trans (pow_le_pow_left₀ (by norm_num) hq' _)) _
  have ha : exp ((p:ℝ)^2)*4*(q:ℝ)^2*(q:ℝ)^n ≤ (q:ℝ)^l := by
    apply le_trans _ (pow_le_pow_right₀ hh h)
    have hh' : (4:ℝ) ≤ (q:ℝ)^2 := by nlinarith only [hq']
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul he hh' (by norm_num) (by positivity)) (by positivity)) (by positivity)).trans
    rw [pow_add,pow_add]
    exact le_of_eq (by ring)
  rw [price,exp_neg]
  have h0 : 0 < (q:ℝ) := by linarith only [hq']
  field_simp
  linarith only [ha]

end Random
end DQ
end FourTerm
