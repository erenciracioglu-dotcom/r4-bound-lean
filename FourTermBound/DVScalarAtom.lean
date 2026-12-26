module

public import FourTermBound.DVTwists
public import FourTermBound.DVModelPrice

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

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

lemma Twist.enlarge (hτ : Twist A r τ) (h : r ≤ s) : Twist A s τ := by
  refine ⟨hτ.1,hτ.2.imp_right ?_⟩
  rintro ⟨h₁,q,hq,hb,h₂⟩
  refine ⟨h₁,q,hq,hb.trans (exp_monotone h),?_⟩
  intro x hx y hy he t ht hu hv
  exact (h₂ x hx y hy he t ht hu hv).trans
    (mul_le_mul_of_nonneg_right (exp_monotone h) ht)

lemma Twist.conjugate (hτ : Twist A r τ) : Twist A r (fun x => conj (τ x)) := by
  refine ⟨fun x hx => by simpa using hτ.1 x hx,?_⟩
  rcases hτ.2 with h|⟨h₁,q,hq,hb,h₂⟩
  · exact Or.inl (fun x hx => by simp [h x hx])
  right
  refine ⟨fun x hx ht => h₁ x hx (fun he => ht (by simp [he])),q,hq,hb,?_⟩
  intro x hx y hy he t ht hu hv
  rw [← map_sub,RCLike.norm_conj]
  exact h₂ x hx y hy he t ht hu hv

lemma smaller_budget (hb : 100 ≤ b) : b ≤ (b^32)^60 := by
  rw [← pow_mul]
  exact le_self_pow₀ (by linarith only [hb]) (by decide)

lemma fits_budget (hb : 100 ≤ b) : (b^32)^60 ≤ b^10000 := by
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

/-- Real DP models. Their atoms are real parts of rotated site twists. -/
abbrev Scalar (A : Chart p w U) (b : ℝ) (a₀ : Pt I.n → ℝ) :=
  Model I.sites (level b) (rate b) (oriented (Twist A ((b^32)^60)))
    (Quiet I.sites (Twist A ((b^32)^60)) (rate b)) a₀

variable {a₀ : Pt I.n → ℝ}

theorem scalar_exists (A : Chart p w U) (b : ℝ) (ha : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    Nonempty (Scalar A b a₀) :=
  local_model ⟨_,I.origin⟩ (level_pos b) (rate_pos b) (fun _ ht => ht.1) ha

theorem scalar_ambient (D : Scalar A b a₀) (hb : 100 ≤ b) (ht : Twist A b τ) :
    correlation I.sites τ (fun x => a₀ x - sumAt (rate b) D.g x) ≤ exp (-(b^4)) :=
  (D.residual (ht.enlarge (smaller_budget hb)) ht.1).trans (scalar_error hb)

end LiftLaw
end DN
end FourTerm
