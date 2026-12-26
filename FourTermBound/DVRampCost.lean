module

public import FourTermBound.DVStrips

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


def wallError (S : Setup p w U m k) (A : Walls I.n (B p)) (D : Pt I.n → ℝ) (i : Pt I.n) :=
  exp (B p^13) * (exp (B p^12)*A.zone S i + cutoff (S.localArg i)*D i)

lemma wallError_nonneg (A : Walls I.n (B p)) {D : Pt I.n → ℝ} (hD : ∀ i, 0 ≤ D i)
    (i : Pt I.n) : 0 ≤ wallError S A D i :=
  mul_nonneg (exp_pos _).le (add_nonneg (mul_nonneg (exp_pos _).le (indicator_nonneg _))
    (mul_nonneg (cutoff_cap _).1 (hD i)))

lemma wallError_price {x μ : ℝ} (hx : 100 ≤ x) (hμ : 0 < μ) :
    exp (x^13)*(exp (x^12)*(2*x*(μ*exp (-(x^30)/2))) + μ*exp (-(x^80)/4)) ≤
      μ*exp (-(x^18)) := by
  have h₀ : 1 ≤ x := by linarith only [hx]
  have hv : 2*x ≤ exp (2*x) := by linarith only [add_one_le_exp (2*x)]
  have hz : 2 ≤ exp 2 := by linarith only [add_one_le_exp 2]
  have he : exp (-(x^80)/4) ≤ exp (x^12)*(exp (2*x)*exp (-(x^30)/2)) := by
    rw [← exp_add,← exp_add,exp_le_exp]
    linarith only [power_step hx (by decide : 30 < 80),hx,pow_nonneg (by linarith only [hx] :
      0 ≤ x) 12,pow_nonneg (by linarith only [hx] : 0 ≤ x) 30]
  rw [mul_left_comm (2*x) μ,mul_left_comm (exp (x^12)) μ,← mul_add,mul_left_comm _ μ]
  apply mul_le_mul_of_nonneg_left _ hμ.le
  apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hv (exp_pos _).le) (exp_pos _).le) he) (exp_pos _).le)
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hz (by positivity))
    (exp_pos _).le).trans
  simp only [← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 18 < 30),pow_le_pow_right₀ h₀ (by decide : 12 ≤ 18),
    pow_le_pow_right₀ h₀ (by decide : 13 ≤ 18),le_self_pow₀ h₀ (by decide : (18:ℕ) ≠ 0),hx]

theorem wallError_avg (A : Walls I.n (B p)) (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (hs : Strips S) {D : Pt I.n → ℝ}
    (hD : avg I.sites (fun i => cutoff (S.localArg i)*D i) ≤ S.μ*exp (-(B p^80)/4)) :
    avg I.sites (wallError S A D) ≤ S.μ*exp (-(B p^18)) := by
  unfold wallError
  rw [avg.mul,avg.add,avg.mul]
  exact (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (A.zone_bound hn hs) (exp_pos _).le) hD) (exp_pos _).le).trans
    (wallError_price hx S.μ_pos)

end DT
end FourTerm
