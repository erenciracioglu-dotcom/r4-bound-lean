module

public import FourTermBound.DVBeforeRegular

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


lemma real_pairs_B (h : 100 ≤ B p) : (realPairs p:ℝ) ≤ B p := by
  have hp : 1 ≤ p := by
    by_contra! hp
    have hz : p = 0 := by omega
    rw [B,hz,Nat.cast_zero,zero_pow (by decide : (10^14:ℕ) ≠ 0)] at h
    norm_num at h
  rw [B,realPairs,Nat.cast_pow]
  exact pow_le_pow_right₀ (by exact_mod_cast hp) (by decide)

def shiftCharge (p : ℕ) := (realPairs p:ℝ) / exp (-(5*B p))

lemma shiftCharge_bound (h : 100 ≤ B p) : shiftCharge p ≤ exp (B p^2) := by
  have hl := real_pairs_B h
  have ht : (realPairs p:ℝ) ≤ exp (B p) := by linarith only [hl,add_one_le_exp (B p)]
  rw [shiftCharge,div_eq_mul_inv,exp_neg,inv_inv]
  apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  nlinarith only [h]

def hessianPrice (p : ℕ) := exp (E p/1000)

lemma adjust_price (h : 100 ≤ B p) :
    shiftCharge p * hessianPrice p ≤ reserveLip p := by
  apply (mul_le_mul_of_nonneg_right (shiftCharge_bound h) (exp_pos _).le).trans
  rw [reserveLip,← exp_add,exp_le_exp]
  linarith only [lip_room h,power_step h (by decide : 2 < 81),sq_nonneg (B p)]

lemma length_small (call : Call p C δ w t I f U) (S : Setup p w U m k) (O : Outputs S)
    {l : ℕ} (hl : l ≤ vars p I.n O.a (S.n+S.s)) : (l:ℝ) ≤ B p := by
  have hz := O.dims
  have ha : O.a ≤ d := by omega
  have hv := call.forecast.base O.a _ ha S.inputs
  have ht := log_nonneg ((le_div_iff₀ call.target).mpr (show 1*t ≤ 1 by simpa using call.below))
  have hg := (exp_pos _).trans_le call.forecast.gapLo
  have hh := log_nonneg ((le_div_iff₀ hg).mpr (show 1*gap p ≤ 1 by linarith only [call.forecast.gapHi]))
  apply (Nat.cast_le (α:=ℝ) |>.mpr hl).trans
  linarith only [ht,hh,hv,Nat.cast_nonneg (α:=ℝ) I.n,Nat.cast_nonneg (α:=ℝ) d]

end DT
end FourTerm
