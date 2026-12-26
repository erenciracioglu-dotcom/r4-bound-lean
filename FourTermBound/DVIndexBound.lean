module

public import FourTermBound.DVColumnRatio

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {V : Progressions n}

lemma threshold (hb : 100 ≤ b) :
    (↑⌈exp (1000*b)⌉₊:ℝ)^9 ≤ exp (b^4) := by
  have hu : (↑⌈exp (1000*b)⌉₊:ℝ) ≤ exp (1001*b) := by
    apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
    rw [show 1001*b = 1000*b+b by ring,exp_add]
    have he : 1 ≤ exp (1000*b) := one_le_exp_iff.mpr (by linarith only [hb])
    nlinarith only [he,mul_le_mul_of_nonneg_left
      (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos (1000*b)).le]
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) hu 9).trans
  rw [← exp_nat_mul,exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  have h₂ : 100*b ≤ b^2 := by nlinarith only [hb]
  have h₃ : 100*b^2 ≤ b^3 := by nlinarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg b)]
  linarith only [h₂,h₃,hb,pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide : 3 ≤ 4)]

def large (b : ℝ) (X : Table 32 j) :=
  Full (rows X) ∧ exp (b^4) < (index (rows X):ℝ)

theorem index_bound {V : Progressions 32} (hv : Long V L b) (hb : 100 ≤ b)
    (hL : 0 < L) (hj : j ≤ 3) :
    freq (cubes j V) (large b) ≤ exp (-700*b) := by
  let D := ⌈exp (1000*b)⌉₊
  have hd : 0 < D := Nat.ceil_pos.mpr (exp_pos _)
  have he : exp (1000*b) ≤ (D:ℝ) := Nat.le_ceil _
  have hi (X : Table 32 j) (_ : X ∈ cubes j V) (h : large b X) : excess D X := by
    have hh : (D:ℝ)^9 < (index (rows X):ℝ) := (threshold hb).trans_lt h.2
    refine ⟨h.1,?_⟩
    change D^9 < index (rows X)
    exact_mod_cast hh
  apply (freq.mono hi).trans
  apply (hv.compare hb hL hj _).trans
  apply (mul_le_mul_of_nonneg_left (excess_bound hj hL hd) (exp_pos _).le).trans
  have hc : (2:ℝ)^7*48^10 ≤ exp (17*b) := by
    have h : 48 ≤ exp b := by linarith only [hb,add_one_le_exp b]
    apply (mul_le_mul (pow_le_pow_left₀ (by norm_num)
      (show 2 ≤ exp b by linarith only [h]) 7) (pow_le_pow_left₀ (by norm_num) h 10)
      (by norm_num) (by positivity)).trans
    rw [← pow_add,← exp_nat_mul]
    norm_num
  apply (mul_le_mul_of_nonneg_left (div_le_div₀ (exp_pos _).le hc (exp_pos _) he)
    (exp_pos _).le).trans
  rw [← exp_sub,← exp_add,exp_le_exp]
  norm_num only [Nat.cast_ofNat]
  linarith only [hb]

end Count
end Cubes
end FourTerm
