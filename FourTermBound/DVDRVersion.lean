module

public import FourTermBound.DVDRFixed

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

/-- Explicit version at every target, with the two selected unprimed
entries of each coordinate represented by fresh independent uniforms.
The dummy cube variables at the selected positions are ignored. -/
structure Version (K : Vec a → Measure (Vec m)) (D : ℝ) where
  V : Vec m → View a m
  gain : Vec m → ℝ
  good : ∀ᵐ x ∂cubeLaw m, (V x).A.Good (gain x)
  finite : Integrable (fun x => gain x^(a+1)) (cubeLaw m)
  bound : (∫ x, gain x^(a+1) ∂cubeLaw m) ≤ D
  solve : ∀ g : Vec m → ℝ, Measurable g → (∀ z, |g z| ≤ 1) → ∀ p,
    Expected (cubeLaw m) (fun x => (V x).read g p) (∫ z, g z ∂K p)

namespace Version
variable {K : Vec a → Measure (Vec m)} {D : ℝ} (W : Version K D) {g : Vec m → ℝ}

include W in
theorem lip (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1)
    (hl : UnitLip g L) (hL : 0 ≤ L) {p q : Vec a} (hr : 0 ≤ r) (hpq : ∀ i, |p i-q i| ≤ r) :
    |(∫ z, g z ∂K p) - ∫ z, g z ∂K q| ≤ D * (L+16*a) * r := by
  have h₁ := W.solve g hg hb p
  have h₂ := W.solve g hg hb q
  rw [← h₁.value,← h₂.value,← integral_sub h₁.finite h₂.finite,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  have ht : Integrable (fun x => W.gain x^(a+1)*((L+16*a)*r)) (cubeLaw m) :=
    W.finite.mul_const _
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) ht
    (W.good.mono fun x hx => by
      dsimp only
      rw [Real.norm_eq_abs]
      exact (W.V x).read_lip hx hg hb hl hL hr hpq)).trans
  rw [integral_mul_const,mul_assoc D]
  exact mul_le_mul_of_nonneg_right W.bound (by positivity)

include W in
lemma mass (p : Vec a) : (∫ _z, (1:ℝ) ∂K p) ≤ D := by
  have h := W.solve (fun _ => 1) measurable_const (by simp) p
  rw [← h.value]
  apply (integral_mono_ae h.finite W.finite _).trans W.bound
  apply W.good.mono
  intro x hx
  exact (le_abs_self _).trans (((W.V x).read_cap (by simp : ∀ _z : Vec m, |(1:ℝ)| ≤ 1) p).trans
    (((W.V x).A.jac_le hx).trans (pow_le_pow_right₀ hx.large (Nat.le_succ a))))

end Version
end DR
end FourTerm
