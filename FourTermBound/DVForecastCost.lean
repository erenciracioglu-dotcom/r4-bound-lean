module

public import FourTermBound.DVForecastChange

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
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

namespace Smooth
variable (S : J.Smooth R z)

lemma total_charge (hb : 100 ≤ b) (hz : b ≤ z) {j : ℝ} (hj : j ≤ exp (b^13)) :
    priceFactor b * (j * exp (-(z^29)) + j * exp (-(z^24))) ≤ exp (-(z^23)) := by
  have h₀ : 0 ≤ priceFactor b := by unfold priceFactor;positivity
  have hc : priceFactor b * j ≤ exp (b^14) := by
    apply (mul_le_mul_of_nonneg_left hj h₀).trans
    apply le_trans _ (charge hb)
    exact le_of_eq (by unfold priceFactor;ring)
  have hl := hb.trans hz
  have h₁ : 1 ≤ z := by linarith only [hl]
  have he := exp_monotone (neg_le_neg (pow_le_pow_right₀ h₁ (by decide : 24 ≤ 29)))
  have ht : exp (-(z^29))+exp (-(z^24)) ≤ exp 1*exp (-(z^24)) := by
    apply (add_le_add he le_rfl).trans
    rw [← two_mul]
    exact mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1]) (exp_pos _).le
  rw [← mul_add,← mul_assoc]
  apply (mul_le_mul hc ht (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hl (by decide : 23 < 24),one_le_pow₀ h₁ (n:=23),
    pow_le_pow_left₀ (by linarith only [hb] : 0 ≤ b) hz 14,
    pow_le_pow_right₀ h₁ (by decide : 14 ≤ 23)]

include call hg in
theorem loss (hm : exp (-(b^6)) ≤ A.μ) :
    avg I.sites (fun i => |J.weight R h i - S.value h i|) ≤ exp (-(z^23)) := by
  apply (avg.mono (fun i _ => S.change h call hg i hm)).trans
  rw [avg.mul,avg.add,avg.const I.present]
  apply le_trans _ (total_charge (A.big.trans J.room) S.low (J.safe R call).jac)
  exact mul_le_mul_of_nonneg_left (add_le_add S.close le_rfl) (by unfold priceFactor;positivity)

end Smooth
end Segment
end DN
end FourTerm
