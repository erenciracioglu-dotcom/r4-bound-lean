module

public import FourTermBound.DVDMCover

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



namespace Strip
variable {x : ℝ} {j : Fin I.n} {r : Vec I.n} {c : ℝ}

lemma loss (hb : 100 ≤ B p) (S : Setup p w U m k) :
    siteLoss p ≤ S.μ * exp (-(100*E p)) := by
  have he := dm_long hb
  have hp : P p ≤ E p^3+1 := by
    rw [P,T]
    exact (ceil_log (x:=E p^3) (one_le_pow₀ (by linarith only [he]))).2
  apply le_trans _ (mul_le_mul_of_nonneg_right S.mass (exp_pos _).le)
  rw [siteLoss,← exp_add,exp_le_exp]
  linarith only [hp,power_step he (by decide : 3 < 6),power_step he (by decide : 1 < 3),
    he]

lemma price (hx : 100 ≤ x) (hd : (d:ℝ) ≤ x) {μ e : ℝ}
    (hμ : 0 < μ) (he : e ≤ μ * eta x) :
    (9:ℝ)^d * ((μ*exp (x^5)+e)*((8*x+1)*eta x)+e) ≤ μ * exp (-(x^30)/2) := by
  have hx₀ : 1 ≤ x := by linarith only [hx]
  have h₁ : 0 < eta x := exp_pos _
  have h₂ : eta x ≤ exp (x^5) := by
    apply exp_monotone
    linarith only [pow_nonneg (zero_le_one.trans hx₀) 30,pow_nonneg (zero_le_one.trans hx₀) 5]
  have h₃ : e ≤ μ*exp (x^5) := he.trans (mul_le_mul_of_nonneg_left h₂ hμ.le)
  have h₄ : e ≤ μ*exp (x^5)*((8*x+1)*eta x) := by
    apply he.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ h₁.le
    exact (le_mul_of_one_le_right hμ.le (one_le_exp (by positivity))).trans
      (le_mul_of_one_le_right (mul_pos hμ (exp_pos _)).le (by linarith only [hx]))
  have h₅ : (9:ℝ)^d ≤ exp (9*x) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num)
      (show 9 ≤ exp 9 by linarith only [add_one_le_exp 9]) _)
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [hd]
  have h₆ : 8*x+1 ≤ exp (8*x) := add_one_le_exp _
  have h₇ : 3 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_right (add_le_add le_rfl h₃) (by positivity)) h₄)
    (by positivity : 0 ≤ (9:ℝ)^d)).trans
  rw [show (9:ℝ)^d * ((μ*exp (x^5) + μ*exp (x^5))*((8*x+1)*eta x) +
      μ*exp (x^5)*((8*x+1)*eta x)) = μ*((9:ℝ)^d * (3*(exp (x^5)*((8*x+1)*eta x)))) by ring]
  apply mul_le_mul_of_nonneg_left _ hμ.le
  apply (mul_le_mul h₅ (mul_le_mul h₇ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h₆ h₁.le) (exp_pos _).le) (by positivity)
    (exp_pos _).le) (by positivity) (exp_pos _).le).trans
  simp only [eta,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 5 < 30),le_self_pow₀ hx₀ (by decide : (5:ℕ) ≠ 0),hx]

end Strip
end DT
end FourTerm
