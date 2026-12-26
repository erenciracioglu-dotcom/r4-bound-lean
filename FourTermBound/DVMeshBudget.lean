module

public import FourTermBound.DVMeshDet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

attribute [local irreducible] npowRec

def depth (b : ℝ) := ⌈b⌉₊ * 126

lemma enough (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) : (n:ℝ) ≤ 2^(depth b) := by
  rw [depth,pow_mul]
  apply hn.trans
  apply pow_le_pow_left₀ (by linarith only [hb])
  exact (Nat.le_ceil b).trans (by exact_mod_cast (show ⌈b⌉₊ < 2^⌈b⌉₊ from Nat.lt_two_pow_self).le)

lemma step {j m : ℕ} (hb : 100 ≤ b) (h : j < m) : 100*b^j ≤ b^m := by
  have hp : 1 ≤ b := by linarith only [hb]
  apply le_trans _ (pow_le_pow_right₀ hp (show j+1 ≤ m from h))
  rw [pow_succ,mul_comm]
  exact mul_le_mul_of_nonneg_left hb (pow_nonneg (by linarith only [hb]) j)

lemma depth_bound (hb : 100 ≤ b) : (depth b:ℝ) ≤ b^3 := by
  have h : 100*b ≤ b^2 := by simpa only [pow_one] using step hb (by decide : 1 < 2)
  rw [depth,Nat.cast_mul,Nat.cast_ofNat]
  linarith only [Nat.ceil_lt_add_one (show 0 ≤ b by linarith only [hb]),hb,h,
    step hb (by decide : 2 < 3)]

lemma rank_price (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) : (n:ℝ) ≤ exp (b^3) := by
  have h : 100*b ≤ b^2 := by simpa only [pow_one] using step hb (by decide : 1 < 2)
  apply hn.trans
  apply (pow_le_pow_left₀ (show 0 ≤ b by linarith only [hb])
    (show b ≤ exp b by linarith only [add_one_le_exp b]) 126).trans
  rw [← exp_nat_mul,Nat.cast_ofNat,exp_le_exp]
  linarith only [step hb (by decide : 2 < 3),h,hb]

lemma factorial_price (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) :
    (n.factorial:ℝ) ≤ exp (b^129) := by
  have h0 : 0 ≤ b := by linarith only [hb]
  apply le_trans (by exact_mod_cast Nat.factorial_le_pow n : (n.factorial:ℝ) ≤ (n:ℝ)^n)
  apply (pow_le_pow_left₀ (by positivity) (rank_price hb hn) n).trans
  rw [← exp_nat_mul,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hn (pow_nonneg h0 3)).trans_eq (by rw [← pow_add])

lemma four_price (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) :
    (4:ℝ)^n ≤ exp (b^129) := by
  apply (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
    (show (4:ℝ) ≤ exp 4 by linarith only [add_one_le_exp 4]) n).trans
  rw [← exp_nat_mul,exp_le_exp]
  linarith only [hn,step hb (by decide : 126 < 129),Nat.cast_nonneg (α:=ℝ) n]

end DG.Mesh
end FourTerm
