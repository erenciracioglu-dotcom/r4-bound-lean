module

public import FourTermBound.DVEquality
public import FourTermBound.DVJointScore

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing

variable {n a l : ℕ} {x w c : ℝ} {R : Blocks n a l} {V : Progressions n} {S : Vec a}

def smallCost (x : ℝ) := exp (x^253) * allowance x + exp (x^100001) * reserve x

def indicator (p : Prop) : ℝ := if p then 1 else 0

lemma charge_eq (x w c : ℝ) (R : Blocks n a l) (V : Progressions n)
    (S : Vec a) (z : Pt a) (φ : Pt n → ℝ) :
    massFactor S * avg V.support (fun u =>
      w * (if R.products u = z then 1 else 0) * (c * φ u - allowance x) - reserve x) =
    w * (c * R.observe V S z φ) -
      w * R.loads V S z * allowance x - massFactor S * reserve x := by
  have he : (fun u =>
      w * (if R.products u = z then 1 else 0) * (c * φ u - allowance x) - reserve x) =
      (fun u => w * (c * (if R.products u = z then φ u else 0)) -
        w * (if R.products u = z then 1 else 0) * allowance x - reserve x) := by
    funext u
    split <;> ring
  rw [he,avg.sub,avg.sub,avg.const V.present,avg.mul,avg.mul,avg.mul_right,avg.mul]
  unfold Blocks.loads Blocks.observe
  ring

lemma charge {z : Pt a} {φ ψ : Pt n → ℝ} (act gate : Prop)
    (hw : 0 ≤ w ∧ w ≤ 1) (hs : ∀ i, 0 < S i)
    (hm : massFactor S ≤ exp (x^100001)) (hl : R.loads V S z ≤ exp (x^253))
    (he : act → ∀ u, ψ u = if R.products u = z then 1 else 0) :
    (if act ∧ gate then w * (c * R.observe V S z φ) else 0) ≤
      massFactor S * avg V.support (fun u => before act gate (w * ψ u) c (φ u)
        (allowance x) (reserve x)) + smallCost x * indicator act := by
  have h₀ : 0 ≤ allowance x := (exp_pos _).le
  have h₁ : 0 ≤ reserve x := (exp_pos _).le
  have h₂ := mul_le_mul_of_nonneg_right hm h₁
  have h₃ := mul_nonneg (exp_pos (x^253)).le h₀
  by_cases h : act
  · have h₄ := (mul_le_of_le_one_left
      (show 0 ≤ R.loads V S z from Blocks.observe_nonneg hs (fun _ _ => zero_le_one)) hw.2).trans hl
    by_cases g : gate
    · simp only [before,h,g,and_self,ite_true,indicator,mul_one,he h,charge_eq,smallCost]
      linarith only [h₂,mul_le_mul_of_nonneg_right h₄ h₀]
    · simp only [before,h,g,and_false,ite_true,ite_false,indicator,mul_one,avg.const V.present,smallCost]
      linarith only [h₂,h₃]
  · simp only [before,h,false_and,ite_false,indicator,mul_zero,avg.const V.present,zero_add,le_refl]

end Smoothing
end FourTerm
