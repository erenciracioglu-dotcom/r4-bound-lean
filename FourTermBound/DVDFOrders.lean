module

public import FourTermBound.DVDFLowLevels

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {B n L : ℝ} {k d : ℕ}

def order (B : ℝ) := 2*⌈B^4⌉₊

lemma order_even (B : ℝ) : Even (order B) := ⟨_,two_mul _⟩

lemma one_exp : exp 1 ≤ 4 := by
  have hh : 1/2 ≤ exp (-(1/2)) := by linarith only [add_one_le_exp (-(1/2))]
  rw [exp_neg] at hh
  have ht : exp (1/2) ≤ 2 := by
    have := (le_inv_comm₀ (by norm_num) (exp_pos _)).mp hh
    norm_num at this
    exact this
  calc
    exp 1 = exp (1/2)*exp (1/2) := by rw [← exp_add]; norm_num
    _ ≤ 2*2 := by gcongr
    _ = _ := by norm_num

variable (hB : 100 ≤ B)
include hB

lemma order_limits : 2*B^4 ≤ (order B:ℝ) ∧ (order B:ℝ) ≤ 4*B^4 := by
  rw [order,Nat.cast_mul,Nat.cast_ofNat]
  have h := one_le_pow₀ (show 1 ≤ B by linarith only [hB]) (n:=4)
  constructor
  · exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num)
  linarith only [h,Nat.ceil_lt_add_one (show 0 ≤ B^4 by positivity)]

lemma order_pos : 0 < order B := by
  have hh := (order_limits hB).1
  exact_mod_cast (lt_of_lt_of_le (by positivity) hh : (0:ℝ) < order B)

lemma order_room (hk : (k:ℝ) ≤ B^2) :
    12 * ((order B*k:ℕ):ℝ) ≤ (10*B^3)^2 := by
  rw [Nat.cast_mul]
  have hh := mul_le_mul (order_limits hB).2 hk (Nat.cast_nonneg _) (by positivity)
  nlinarith only [hh,show 0 ≤ B^6 by positivity]

lemma order_size (hk : (k:ℝ) ≤ B^2) : order B*k ≤ ⌊B^8⌋₊ := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul (order_limits hB).2 hk (Nat.cast_nonneg _) (by positivity)).trans
  calc
    _ = 4*B^6 := by ring
    _ ≤ B^2*B^6 := by gcongr; nlinarith only [hB]
    _ = _ := by ring

lemma order_weight (hk : (k:ℝ) ≤ B^2) :
    exp (B^2) * exp (B^2)^k ≤ (4:ℝ)^order B := by
  rw [← exp_nat_mul,← exp_add]
  apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le one_exp (order B))
  rw [← exp_nat_mul,mul_one,exp_le_exp]
  have hh := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hB]) (by decide : (2:ℕ) ≤ 4)
  linarith only [hh,mul_le_mul_of_nonneg_right hk (sq_nonneg B),(order_limits hB).1]

lemma order_error (hn : 0 ≤ n) (hn' : n ≤ exp (B^2)) (hd : (d:ℝ) ≤ B^2) :
    n^(order B*d)*(exp (-(B^19))*(exp (B^2)^d)^order B) ≤ 1 := by
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn hn' _) (by positivity)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_one_iff,
    Nat.cast_mul]
  have ht := mul_le_mul_of_nonneg_right
    (mul_le_mul (order_limits hB).2 hd (Nat.cast_nonneg _) (by positivity)) (sq_nonneg B)
  have hh : 8*B^8 ≤ B^19 := by
    apply le_trans _ (pow_le_pow_right₀ (show 1 ≤ B by linarith only [hB])
      (by decide : (9:ℕ) ≤ 19))
    rw [show B^9=B*B^8 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [hB]) (by positivity)
  linarith only [ht,hh]

end DF.Tensor
end FourTerm
