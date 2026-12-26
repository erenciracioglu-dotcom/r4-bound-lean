module

public import FourTermBound.DVTwistPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 80000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

namespace ScalarWeight
variable {K K₀ K₁ K₂ : Pt I.n → ℂ} {ε : ℝ}

/-- Only the three estimates on the scalar density used in DR §5.
The cap and the twist price have slack for the actual-axis bounds. -/
structure Approx (A : Chart p w U) (b : ℝ) (K : Pt I.n → ℂ) : Prop where
  cap : ∀ x ∈ I.sites, ‖K x‖ ≤ exp (b^40)
  cheap : ∃ K₀, Price A (b^1000) (exp (b^1000)) K₀ ∧
    avg I.sites (fun x => ‖K x-K₀ x‖) ≤ exp (-(b^60))

lemma high_budget (hb : 100 ≤ b) : b^1000 ≤ ((b^2)^32)^60 := by
  rw [← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

lemma test_cost (hb : 100 ≤ b) :
    exp (b^1000) * rate (b^2) + level (b^2)*exp (-(b^60)) ≤ exp (-(b^9)) := by
  rw [rate,level,← pow_mul,← pow_mul]
  exact (add_le_add
    (pay hb (by decide : 1000 < 2*9000) (by decide : 10 < 2*9000))
    (pay hb (by decide : 2*24 < 60) (by decide : 10 < 60))).trans
    (sum_errors hb (by decide) (by decide))

lemma Approx.core (hk : Approx A b K) (hb : 100 ≤ b)
    (hv : ∀ x, ‖g x‖ ≤ level (b^2)) (ht : TestsAt A (b^1000) g (rate (b^2))) :
    ‖cavg I.sites (fun x => K x*g x)‖ ≤ exp (-(b^9)) := by
  obtain ⟨u,hu,he⟩ := hk.cheap
  let C := cavg I.sites (fun x => K x*g x)
  let D := cavg I.sites (fun x => u x*g x)
  have hd : ‖C - D‖ ≤ level (b^2) * exp (-(b^60)) := by
    unfold C D
    rw [← cavg.sub]
    apply (cavg.norm_le_avg _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left he (level_pos _).le)
    rw [← avg.mul]
    apply avg.mono
    intro x _
    rw [← sub_mul,norm_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hv x) (norm_nonneg _)
  apply (norm_le_norm_sub_add C D).trans
  rw [add_comm]
  exact (add_le_add (hu g _ (rate_pos _).le ht) hd).trans (test_cost hb)

variable {a₀ : Pt I.n → ℝ} (D : Scalar A (b^2) a₀)

lemma Approx.smooth (hk : Approx A b K) (hb : 100 ≤ b) :
    ‖cavg I.sites (fun x => K x*(D.H x:ℂ))‖ ≤ exp (-(b^9)) := by
  apply hk.core hb
  · intro x
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact D.trunc x
  intro u hu
  exact D.small u (hu.enlarge (high_budget hb))

lemma Approx.tail (hk : Approx A b K) (hb : 100 ≤ b) :
    ‖cavg I.sites (fun x => K x*(D.R x:ℂ))‖ ≤ exp (-(b^9)) := by
  apply (cavg.norm_le_avg _ _).trans
  have he := Model.tail_error (b:=b^2) D
  have hcost : exp (b^40)*exp (-((b^2)^24)) ≤ exp (-(b^9)) := by
    rw [← pow_mul]
    exact pay hb (by decide : 40 < 2*24) (by decide : 9 < 2*24)
  apply le_trans _ ((mul_le_mul_of_nonneg_left he (exp_pos (b^40)).le).trans hcost)
  rw [← avg.mul]
  apply avg.mono
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hk.cap x hx) (abs_nonneg _)

end ScalarWeight
end LiftLaw
end DN
end FourTerm
