module

public import FourTermBound.DVDAVertical

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {U S : Finset (G × G)} {k : ℕ}

attribute [local irreducible] npowRec

def rounds (t : ℝ) := ⌈2000*t⌉₊

lemma Network.directions (h : Network C f r A) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hr : exp (-3*t) ≤ r) :
    ((vertical A).card:ℝ) ≤ exp (489*t) := by
  have hp := h.positive
  have ht : r⁻¹ ≤ exp (3*t) := by
    rw [neg_mul,exp_neg] at hr
    exact inv_le_of_inv_le₀ (exp_pos _) hr
  have hu := h.vertical_size hf
  rw [← le_inv_mul_iff₀ hp] at hu
  apply hu.trans
  rw [← inv_pow,← pow_mul,← pow_succ']
  apply (pow_le_pow_left₀ (by positivity) ht _).trans
  rw [← exp_nat_mul,exp_le_exp]
  norm_num
  linarith

lemma remove_all (ht : 100 ≤ t) (h : s ≤ exp (489*t)) :
    (3/4)^rounds t * s < 1 := by
  have hc : (3/4:ℝ) ≤ exp (-1/4) := by linarith only [add_one_le_exp (-1/4)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (3/4:ℝ)^rounds t))
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) hc _) (exp_pos _).le)
  rw [← exp_nat_mul,← exp_add,exp_lt_one_iff,rounds]
  linarith only [ht,Nat.le_ceil (2000*t)]

lemma cut_cost (ht : 100 ≤ t) : (4225:ℝ)^rounds t ≤ exp (30000*t) := by
  have hc : (4225:ℝ) ≤ exp 14 := by
    rw [show (14:ℝ)=↑(14:ℕ)*1 by norm_num,exp_nat_mul]
    apply le_trans (by norm_num : (4225:ℝ) ≤ 2^14)
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 1]) _
  apply (pow_le_pow_left₀ (by norm_num) hc _).trans
  rw [← exp_nat_mul,exp_le_exp,rounds]
  linarith only [ht,Nat.ceil_lt_add_one (show 0 ≤ 2000*t by linarith only [ht])]

end DG.Derivatives
end FourTerm
