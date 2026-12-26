module

public import FourTermBound.DVLinearPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

namespace Price

lemma mul (ha : 0 ≤ a) (ha' : a ≤ exp u) (hb : b ≤ exp v) :
    a*b ≤ exp (u+v) := by
  rw [exp_add]
  exact (mul_le_mul_of_nonneg_left hb ha).trans (mul_le_mul_of_nonneg_right ha' (exp_pos _).le)

lemma add (ha : a ≤ exp u) (hb : b ≤ exp u) : a+b ≤ exp (u+1) := by
  rw [exp_add]
  linarith only [ha,hb,mul_le_mul_of_nonneg_left (add_one_le_exp 1) (exp_pos u).le]

variable (hl : 100 ≤ L)
include hl
lemma num {x : ℝ} (h : x ≤ 100) : x ≤ exp L := by linarith only [hl,add_one_le_exp L,h]

omit hl in
lemma size (h : (n:ℝ) ≤ L) : (n:ℝ) ≤ exp L := by linarith only [h,add_one_le_exp L]

lemma lin (h : (n:ℝ) ≤ L) (v : ℝ) :
    n*(8*exp L*exp v) ≤ exp (3*L+v) := by
  apply (mul (by positivity) (size h)
    (mul (by positivity) (mul (by norm_num) (num hl (by norm_num : (8:ℝ) ≤ 100))
      (le_refl (exp L))) (le_refl (exp v)))).trans
  rw [exp_le_exp]
  linarith

lemma quad (h : (n:ℝ) ≤ L) :
    n*(8*(n*(8*(3*exp L)*(2*exp L)))*exp (-(90*L))) ≤ exp (-(80*L)) := by
  have h₁ {y z : ℝ} (hy : y ≤ exp z) := mul (by norm_num) (num hl (by norm_num : (8:ℝ) ≤ 100)) hy
  have h₂ {y z : ℝ} (hy : y ≤ exp z) := mul (by positivity) (size h) hy
  have h₃ := mul (by norm_num) (num hl (by norm_num : (3:ℝ) ≤ 100)) (le_refl (exp L))
  have h₄ := mul (by norm_num) (num hl (by norm_num : (2:ℝ) ≤ 100)) (le_refl (exp L))
  have h₅ := h₂ (mul (by positivity) (h₁ h₃) h₄)
  apply (h₂ (mul (by positivity) (h₁ h₅) (le_refl (exp (-(90*L)))))).trans
  rw [exp_le_exp]
  linarith only [hl]

lemma small : exp (-(80*L)) ≤ 1/4 := by
  rw [exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  linarith only [hl,add_one_le_exp (80*L)]

lemma lift (h : (n:ℝ) ≤ L) : n*(exp L*exp (-(80*L))) < 1 := by
  apply lt_of_le_of_lt (mul (by positivity) (size h)
    (mul (exp_pos _).le (le_refl _) (le_refl _)))
  rw [exp_lt_one_iff]
  linarith only [hl]

lemma reduced :
    exp (-(80*L)) + exp (-(80*L)) + 0 + 2*exp L*exp (6*L)*(2*exp (-(80*L))) ≤
    exp (-(70*L)) := by
  have hw : 6 ≤ exp (3*L) := by linarith only [hl,add_one_le_exp (3*L)]
  have he := mul_le_mul_of_nonneg_right hw (exp_pos (L+6*L+ -(80*L))).le
  rw [← exp_add,show 3*L+(L+6*L+ -(80*L)) = -(70*L) by ring,exp_add,exp_add] at he
  linarith only [he,mul_le_mul_of_nonneg_right
    (one_le_exp (show 0 ≤ L+6*L by linarith only [hl])) (exp_pos (-(80*L))).le,
    show exp (L+6*L)*exp (-(80*L)) = exp L*exp (6*L)*exp (-(80*L)) by rw [exp_add]]

end Price

end DE
end FourTerm
