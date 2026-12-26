module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import FourTermBound.DVWrap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate

def wave (x : ℝ) := Complex.exp (((2*π*x:ℝ):ℂ) * Complex.I)

namespace wave
variable {x y : ℝ}

@[simp] lemma norm (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

@[simp] lemma zero : wave 0 = 1 := by simp [wave]

lemma add (x y : ℝ) : wave (x+y) = wave x * wave y := by
  unfold wave
  rw [mul_add,Complex.ofReal_add,add_mul,Complex.exp_add]

lemma sum {α : Type} (s : Finset α) (f : α → ℝ) : wave (∑ i ∈ s, f i) = ∏ i ∈ s, wave (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha,prod_insert ha,add,ih]

lemma neg (x : ℝ) : wave (-x) = conj (wave x) := by
  unfold wave
  rw [← Complex.exp_conj]
  simp [Complex.conj_I,map_ofNat]

lemma sub (x y : ℝ) : wave (x-y) = wave x * conj (wave y) := by rw [sub_eq_add_neg,add,neg]

@[simp] lemma integer (z : ℤ) : wave z = 1 := by
  rw [wave,← Complex.exp_int_mul_two_pi_mul_I z]
  push_cast
  congr 1
  ring

@[simp] lemma reduced (x : ℝ) : wave (residual x) = wave x := by
  rw [residual,sub,integer,map_one,mul_one]

lemma norm_sub (x : ℝ) : ‖wave x - 1‖ = 2*|sin (π*x)| := by
  have he : (wave x).re = cos (2*π*x) := Complex.exp_ofReal_mul_I_re _
  have hh : (wave x).re*(wave x).re + (wave x).im*(wave x).im = 1 := by
    rw [← Complex.normSq_apply,Complex.normSq_eq_norm_sq,norm,one_pow]
  apply le_antisymm
  all_goals
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) (by positivity)
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.one_re,Complex.one_im,mul_pow,sq_abs]
    rw [mul_assoc 2 π x,Real.cos_two_mul] at he
    nlinarith only [hh,he,sin_sq_add_cos_sq (π*x)]

lemma upper (x : ℝ) : ‖wave x-1‖ ≤ 8*|x| := by
  rw [norm_sub]
  apply le_trans (mul_le_mul_of_nonneg_left abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2))
  rw [abs_mul,abs_of_pos pi_pos]
  linarith only [mul_le_mul_of_nonneg_right pi_le_four (abs_nonneg x)]

lemma lower_center (h : |x| ≤ 1/2) : 4*|x| ≤ ‖wave x-1‖ := by
  have h₁ : π*|x| ≤ π/2 := by linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
  have h₂ := Real.mul_le_sin (by positivity) h₁
  rw [← mul_assoc,div_mul_cancel₀ _ pi_pos.ne'] at h₂
  rw [norm_sub]
  have h₃ : |sin (π*|x|)| = |sin (π*x)| := by
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_nonpos hx,mul_neg,sin_neg,abs_neg]
  linarith only [h₂,le_abs_self (sin (π*|x|)),h₃]

lemma lower (x : ℝ) : 4*|residual x| ≤ ‖wave x-1‖ := by
  have h : |residual x| ≤ 1/2 := by
    rw [residual,nearest,abs_le]
    constructor <;> linarith only [Int.floor_le (x+1/2),Int.lt_floor_add_one (x+1/2)]
  simpa only [reduced] using lower_center h

lemma variation (x y : ℝ) : ‖wave x-wave y‖ ≤ 8*|x-y| := by
  have he : wave x - wave y = (wave (x-y)-1)*wave y := by
    rw [sub_mul,← add,sub_add_cancel,one_mul]
  rw [he,norm_mul,norm,mul_one]
  exact upper _

end wave
end FourTerm
