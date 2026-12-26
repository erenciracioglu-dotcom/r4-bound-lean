module

public import FourTermBound.DVOuterBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX

lemma scale_reciprocal {x : ℝ} (hx : 100 ≤ x) {a : ℕ} (ha : (a:ℝ) ≤ x) :
    (2 / exp (-(5*x))*2)^(a+1) ≤ exp (12*x^2) := by
  have hh : 4 ≤ exp x := by linarith only [hx,add_one_le_exp x]
  have h₁ : 2 / exp (-(5*x))*2 ≤ exp (6*x) := by
    rw [div_eq_mul_inv,exp_neg,inv_inv,show 6*x=x+5*x by ring,exp_add]
    linarith only [mul_le_mul_of_nonneg_right hh (exp_pos (5*x)).le]
  apply (pow_le_pow_left₀ (by positivity) h₁ _).trans
  rw [← Real.exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_one]
  nlinarith only [mul_le_mul_of_nonneg_right ha
    (by linarith only [hx] : 0 ≤ x),hx,sq_nonneg (x-1)]

lemma moment_price {x : ℝ} (hx : 100 ≤ x) {a l : ℕ}
    (ha : (a:ℝ) ≤ x) (hl : (l:ℝ) ≤ x) :
    (2/exp (-(5*x)))^(a+1) + (2/exp (-(5*x))*2)^(a+1)*(a*l)*2 ≤ exp (x^12) := by
  have ht := scale_reciprocal hx ha
  have h₀ : (2/exp (-(5*x)))^(a+1) ≤ exp (12*x^2) :=
    (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity)
      (by norm_num : (1:ℝ) ≤ 2)) _).trans ht
  have he : (a:ℝ)*l ≤ x^2 := by rw [sq]; gcongr
  have hs : 1+2*((a:ℝ)*l) ≤ exp (2*x^2) := by linarith only [he,add_one_le_exp (2*x^2)]
  have hp := mul_le_mul_of_nonneg_left hs (exp_pos (12*x^2)).le
  apply le_trans _ (show exp (12*x^2)*exp (2*x^2) ≤ exp (x^12) by
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hx (by decide : 2 < 12),sq_nonneg x])
  linarith only [h₀,hp,mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ (a:ℝ)*l)]

lemma real_many (call : Call p C δ w t I f U) (O : Outputs S) (hg : GroupSize C t m k) :
    O.a+3 ≤ realPairs p := by
  have hd := O.dims
  have hm : O.a ≤ d := by omega
  have hh := (call.forecast.labels O.a _ _ _ hm S.inputs hg).2.1
  have ht : O.a ≤ (O.a+(m+k)*(1+I.n+32+(S.n+S.s)))^2 :=
    (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) _)
  omega

end DT
end FourTerm
