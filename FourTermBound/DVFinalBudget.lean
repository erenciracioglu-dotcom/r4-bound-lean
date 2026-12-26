module

public import FourTermBound.DVDispatch
public import FourTermBound.DVGridBill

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

variable (call : Call p C δ w t I f U)

def finalBudget (p : ℕ) (w : ℝ) := returnScale (budget p w) ^ 9000000

variable {x y z : ℝ}

lemma final_large (hx : 100 ≤ B p) (w : ℝ) :
    budget p w ≤ finalBudget p w ∧ (B p)^6 ≤ finalBudget p w := by
  have hy := budget_ge p w
  have h₁ : 1 ≤ budget p w := by linarith only [hy,hx]
  unfold finalBudget returnScale
  rw [← pow_mul]
  exact ⟨le_self_pow₀ h₁ (by decide),(pow_le_pow_left₀ (by linarith only [hx]) hy 6).trans
    (pow_le_pow_right₀ h₁ (by decide))⟩

include call in
lemma final_allow (hx : 100 ≤ B p) :
    finalBudget p w ^ 60000 ≤ E p ∧
    exp (finalBudget p w ^ 20000) ≤ (modulusLimit (budget p w):ℝ) := by
  have h₁ : 1 ≤ budget p w := by linarith only [budget_ge p w,hx]
  have h₂ : 1 ≤ returnScale (budget p w) := one_le_pow₀ h₁
  unfold finalBudget modulusLimit
  rw [← pow_mul,← pow_mul]
  exact ⟨(pow_le_pow_right₀ h₂ (by decide)).trans call.late.ds,
    (exp_monotone (pow_le_pow_right₀ h₂ (by decide))).trans (Nat.le_ceil _)⟩

lemma list_cost (hx : 100 ≤ x) (hy : x^6 ≤ y) :
    4 * exp (-y) ≤ exp (-(x^5))/4 := by
  have h₀ : 16 ≤ exp 16 := by linarith only [add_one_le_exp 16]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4),mul_right_comm,show (4:ℝ)*4=16 by norm_num]
  apply (mul_le_mul_of_nonneg_right h₀ (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  have hp : x ≤ x^5 := le_self_pow₀ (by linarith only [hx]) (by decide)
  linarith only [hp,hx,hy,power_step hx (by decide : 5 < 6)]

lemma list_exception (hx : 100 ≤ x) : exp (-(x^2)/2) < exp (-x) :=
  exp_lt_exp.mpr (by nlinarith only [hx])

end DN
end FourTerm
