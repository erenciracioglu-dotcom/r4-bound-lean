module

public import FourTermBound.DVScalarAtom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw DP DT
open scoped ComplexConjugate

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U} {b r : ℝ}

lemma wave_unit (x : ℝ) : ‖wave x‖ = 1 := by
  unfold wave
  exact Complex.norm_exp_ofReal_mul_I _

/-- An exponential phase in the site variables, with real frequencies. -/
def Phase (n : ℕ) (χ : Pt n → ℂ) : Prop :=
  ∃ θ : Fin n → ℝ, ∀ x, χ x = wave (∑ i, θ i * (x i : ℝ))

lemma Phase.unit {n : ℕ} {χ : Pt n → ℂ} (h : Phase n χ) (x : Pt n) : ‖χ x‖ = 1 := by
  obtain ⟨θ,hθ⟩ := h
  rw [hθ x]
  exact wave_unit _

lemma Phase.one (n : ℕ) : Phase n (fun _ => 1) :=
  ⟨fun _ => 0,fun x => by simp [wave]⟩

/-- The atoms of the affine models of DP at `j = 2`: a site twist times an
exponential phase. -/
def TwistPhase (A : Chart p w U) (r : ℝ) (u : Pt I.n → ℂ) : Prop :=
  ∃ τ χ, Twist A r τ ∧ Phase I.n χ ∧ ∀ x, u x = τ x * χ x

lemma TwistPhase.bound {u : Pt I.n → ℂ} (h : TwistPhase A r u) :
    ∀ x ∈ I.sites, ‖u x‖ ≤ 1 := by
  obtain ⟨τ,χ,hτ,hχ,he⟩ := h
  intro x hx
  rw [he x,norm_mul,hχ.unit x,mul_one]
  exact hτ.1 x hx

lemma TwistPhase.of_twist {τ : Pt I.n → ℂ} (h : Twist A r τ) : TwistPhase A r τ :=
  ⟨τ,fun _ => 1,h,Phase.one _,fun _ => (mul_one _).symm⟩

/-- Real DP models at `j = 2`. Their atoms are real parts of rotated site
twists times exponential phases. -/
abbrev Affine (A : Chart p w U) (b : ℝ) (a₀ : Pt I.n → ℝ) :=
  Model I.sites (level b) (rate b) (oriented (TwistPhase A ((b^32)^60)))
    (Quiet I.sites (TwistPhase A ((b^32)^60)) (rate b)) a₀

variable {a₀ : Pt I.n → ℝ}

theorem affine_exists (A : Chart p w U) (b : ℝ) (ha : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    Nonempty (Affine A b a₀) :=
  local_model ⟨_,I.origin⟩ (level_pos b) (rate_pos b) (fun _ ht => ht.bound) ha

/-- The residual of an affine model against a twist times a phase, on the box. -/
theorem affine_ambient (D : Affine A b a₀) (hb : 100 ≤ b) {τ χ : Pt I.n → ℂ}
    (ht : Twist A b τ) (hχ : Phase I.n χ) :
    correlation I.sites (fun x => τ x * χ x) (fun x => a₀ x - sumAt (rate b) D.g x) ≤
      exp (-(b^4)) := by
  have hu : TwistPhase A ((b^32)^60) (fun x => τ x * χ x) :=
    ⟨τ,χ,ht.enlarge (smaller_budget hb),hχ,fun _ => rfl⟩
  exact (D.residual hu hu.bound).trans (scalar_error hb)

/-- The bounded part of an affine model has small correlation with every twist
at the model's budget times every phase. -/
theorem affine_quiet (D : Affine A b a₀) {τ χ : Pt I.n → ℂ}
    (ht : Twist A ((b^32)^60) τ) (hχ : Phase I.n χ) :
    correlation I.sites (fun x => τ x * χ x) D.H ≤ rate b :=
  D.small _ ⟨τ,χ,ht,hχ,fun _ => rfl⟩

end DX
end FourTerm
