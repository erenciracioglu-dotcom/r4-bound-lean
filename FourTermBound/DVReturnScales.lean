module

public import FourTermBound.DVOrdinary
public import FourTermBound.DVReturnLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {n d p : ℕ} {q : ℤ} {B : ℝ}

def phaseTol (B : ℝ) := exp (-(B^8)+2*B^7)
def radius (B : ℝ) (d : ℕ) := exp (-(2*B)) + d*exp (-(B^2))
def sideReq (B : ℝ) (d : ℕ) := B^10 + d*(2*B^8)
def massReq (B : ℝ) (d : ℕ) := exp (-(B^3 + d*(2*B^9)))

lemma step_tol (hb : 100 ≤ B) (hn : (n:ℝ) ≤ B) :
    Corner.fraction B ≤ 2*phaseTol B ∧
    (n:ℝ)*(exp (B^7)*Corner.fraction B) ≤ phaseTol B := by
  have ht : 1 ≤ B := by linarith only [hb]
  have hn' : (n:ℝ) ≤ exp (B^7) := by
    linarith only [hn,le_self_pow₀ ht (by decide : (7:ℕ) ≠ 0),add_one_le_exp (B^7)]
  unfold Corner.fraction phaseTol
  constructor
  · rw [two_mul]
    apply le_add_of_le_of_nonneg (exp_monotone _) (exp_pos _).le
    linarith only [one_le_pow₀ ht (n:=7)]
  · apply le_trans (mul_le_mul_of_nonneg_right hn' (by positivity))
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only

lemma denom_price (hb : 100 ≤ B) :
    2*(B^3)^2 ≤ B^7 := by
  rw [← pow_mul,show (3:ℕ)*2=6 from rfl]
  linarith only [power_step hb (by decide : 6 < 7),pow_nonneg
    (by linarith only [hb] : 0 ≤ B) 6]

lemma size_stride (hb : 100 ≤ B) (hp : (p:ℝ) ≤ exp (B^7))
    (hq : |(q:ℝ)| ≤ exp (2*(B^3)^2)) :
    ((p*q.natAbs:ℕ):ℝ) ≤ exp (B^8) := by
  rw [Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  apply le_trans (mul_le_mul hp hq (abs_nonneg _) (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only [denom_price hb,power_step hb (by decide : 7 < 8),
    pow_nonneg (by linarith only [hb] : 0 ≤ B) 7]

lemma small_perturbation (hb : 100 ≤ B) (hn : (n:ℝ) ≤ B) :
    exp (2*(B^3)^2) * phError n (exp (B^7)) (phaseTol B) ≤ exp (-(B^2)) := by
  have ht : 1 ≤ B := by linarith only [hb]
  have hx := le_self_pow₀ ht (by decide : (7:ℕ) ≠ 0)
  have hn' : (n:ℝ) ≤ exp (B^7) := by linarith only [hn,hx,add_one_le_exp (B^7)]
  have h₁ : (n:ℝ)^2*exp (B^7) ≤ exp (3*B^7) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hn' 2)
      (exp_pos _).le)
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only
  have h₂ : 1 + 4*(n:ℝ)^2*exp (B^7) ≤ exp (4*B^7) := by
    have h₃ := one_le_exp_iff.mpr (show 0 ≤ 3*B^7 by positivity)
    have h₄ : 5 ≤ exp (B^7) := by linarith only [add_one_le_exp (B^7),hb,hx]
    rw [show 4*B^7 = B^7+3*B^7 by ring,exp_add]
    linarith only [h₁,h₃,mul_le_mul_of_nonneg_right h₄ (exp_pos (3*B^7)).le]
  have he : phError n (exp (B^7)) (phaseTol B) =
      (1+4*(n:ℝ)^2*exp (B^7))*phaseTol B := by unfold phError; ring
  rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ phaseTol B from (exp_pos _).le)) (exp_pos _).le)
  rw [phaseTol,← exp_add,← exp_add,exp_le_exp]
  linarith only [denom_price hb,power_step hb (by decide : 7 < 8),
    pow_le_pow_right₀ ht (by decide : 2 ≤ 7),hx,hb]

lemma endpoints (hb : 100 ≤ B) (hd : (d:ℝ) ≤ B) :
    radius B d ≤ exp (-B) ∧ sideReq B d ≤ B^12 ∧ exp (-(B^11)) ≤ massReq B d := by
  have ht : 1 ≤ B := by linarith only [hb]
  have h₀ : (d:ℝ)+1 ≤ exp B := by linarith only [hd,add_one_le_exp B]
  refine ⟨?_,?_,?_⟩
  · have h : exp (-(B^2)) ≤ exp (-(2*B)) := exp_monotone (by nlinarith only [hb])
    have he := mul_le_mul_of_nonneg_right h₀ (exp_pos (-(2*B))).le
    rw [← exp_add,show B + -(2*B) = -B by ring] at he
    unfold radius
    linarith only [he,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) d)]
  · unfold sideReq
    linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ B^8),
      pow_le_pow_right₀ ht (by decide : 9 ≤ 10),power_step hb (by decide : 10 < 12),
      one_le_pow₀ ht (n:=10)]
  · rw [massReq,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ B^9),
      pow_le_pow_right₀ ht (by decide : 3 ≤ 10),power_step hb (by decide : 10 < 11),
      one_le_pow₀ ht (n:=10)]

end DK
end FourTerm
