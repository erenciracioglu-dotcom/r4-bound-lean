module

public import FourTermBound.DVDADense
public import FourTermBound.DVMeshRamp

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DA.Price
open DG.Mesh
attribute [local irreducible] npowRec
set_option exponentiation.threshold 4096
variable {b r : ℝ} {n d k : ℕ}

def a (b : ℝ) := 1000*b^20
def level (b : ℝ) := 1000000*b^40

lemma high (hb : 10^600 ≤ b) : 1000 ≤ b := by
  exact le_trans (by norm_num : (1000:ℝ) ≤ 10^600) hb

lemma one (hb : 10^600 ≤ b) : 1 ≤ b := by linarith only [high hb]

lemma level_ok (hb : 10^600 ≤ b) : ShiftRoth.Scale (level b) (a b) := by
  constructor
  · unfold a
    linarith only [one_le_pow₀ (one hb) (n:=20)]
  unfold a level
  ring

lemma wide (hb : 10^600 ≤ b) : 10^450 ≤ a b := by
  have ht := le_self_pow₀ (one hb) (by decide : 20 ≠ 0)
  have hl := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (by decide : 450 ≤ 600)
  unfold a
  linarith only [hl,hb,ht,high hb]

lemma log_price (hb : 10^600 ≤ b) (hr : 0 < r) (hc : r ≤ b^125) :
    log r ≤ b^2 := by
  have he := log_le_log hr hc
  rw [log_pow] at he
  norm_num at he
  linarith only [he,log_le_sub_one_of_pos (zero_lt_one.trans_le (one hb)),
    mul_le_mul_of_nonneg_right (high hb) (zero_le_one.trans (one hb)),high hb]

lemma rank_price (hb : 10^600 ≤ b) (hn : (n:ℝ) ≤ 10^525*(level b)^3) :
    ((n+1:ℕ):ℝ) ≤ b^121 := by
  have hc : (2:ℝ)*10^525*1000000^3 ≤ b := le_trans (by norm_num) hb
  have hp := mul_le_mul_of_nonneg_right hc (pow_nonneg (zero_le_one.trans (one hb)) 120)
  rw [Nat.cast_add,Nat.cast_one]
  unfold level at hn
  linarith only [hn,hp,one_le_pow₀ (one hb) (n:=120)]

lemma dense_price (hb : 10^600 ≤ b) : 10^540*(level b)^4*log (a b) ≤ b^163 := by
  have hp := one hb
  have h0 := zero_le_one.trans hp
  have hl : a b ≤ b^125 := by
    unfold a
    exact (mul_le_mul_of_nonneg_right (high hb) (by positivity : 0 ≤ b^20)).trans
      (le_trans (le_of_eq (by ring : b*b^20 = b^21)) (pow_le_pow_right₀ hp (by decide)))
  apply (mul_le_mul_of_nonneg_left (log_price hb (level_ok hb).pos hl)
    (by positivity : 0 ≤ (10:ℝ)^540*(level b)^4)).trans
  have hc : (10:ℝ)^540*1000000^4 ≤ b := le_trans (by norm_num) hb
  unfold level
  linarith only [mul_le_mul_of_nonneg_right hc (pow_nonneg h0 162)]

end DA.Price
end FourTerm
