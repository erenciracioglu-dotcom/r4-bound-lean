module

public import FourTermBound.DVLabelPrices
public import FourTermBound.DVForecastIdentity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

include call in
lemma omitted_cap (A : Chart p w U) (hb : B p ≤ b) :
    massFactor A.N ≤ exp (b^3) := by
  have hl := A.big.trans hb
  have ho : A.o ≤ d := by have := A.dims;omega
  refine axis_exp (j:=2) hl ((Nat.cast_le.mpr ho).trans (call.capacity.trans hb))
    (fun i => (A.omitted i).2.trans (exp_monotone ?_)) (fun i => (A.omitted i).1)
  nlinarith only [hl,hb]

include call in
lemma base_cap (A : Chart p w U) (hb : B p ≤ b) : |base A x| ≤ exp (b^3) := by
  rw [base]
  split
  · have ht := factor_pos (fun i => (A.omitted i).1)
    rw [abs_mul,abs_of_pos ht,abs_of_nonneg (cutoff_cap _).1]
    exact (mul_le_of_le_one_right ht.le (cutoff_cap _).2).trans (omitted_cap call A hb)
  rw [abs_zero]
  exact (exp_pos _).le

lemma charge (hb : 100 ≤ b) :
    exp (b^3) * (exp (b^13)*exp (b^12)) * (exp (b^3)*exp (b^3)*exp (b^12)) *
      exp (b^6) ≤ exp (b^14) := by
  simp only [← exp_add,exp_le_exp]
  have h₁ : 1 ≤ b := by linarith
  linarith only [power_step hb (by decide : 13 < 14),
    pow_le_pow_right₀ h₁ (by decide : 3 ≤ 13),pow_le_pow_right₀ h₁ (by decide : 6 ≤ 13),
    pow_le_pow_right₀ h₁ (by decide : 12 ≤ 13),one_le_pow₀ h₁ (n:=13)]

include call hg in
theorem cap (hm : exp (-(b^6)) ≤ A.μ) : |J.weight R h x| ≤ exp (b^14) := by
  have hp := (exp_pos _).trans_le hm
  have ht := inv_anti₀ (exp_pos _) hm
  rw [exp_neg,inv_inv] at ht
  rw [weight,div_eq_mul_inv,abs_mul,abs_mul,abs_mul,abs_of_pos (inv_pos.mpr hp)]
  apply le_trans _ (charge (A.big.trans J.room))
  exact mul_le_mul (mul_le_mul (mul_le_mul (base_cap call x A J.room)
    (J.volume_cap R h x call) (abs_nonneg _) (exp_pos _).le) (J.labels_cap R call hg x)
    (abs_nonneg _) (by positivity)) ht (inv_pos.mpr hp).le (by positivity)

end Segment
end DN
end FourTerm
