module

public import FourTermBound.DVClipRotation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop} {n k : ℕ}

open scoped ComplexConjugate
variable {P : (α → ℂ) → Prop} {u : α → ℂ}

lemma expand_real (z : ℂ) : (z.re:ℂ) = (1/2:ℂ)*z + (1/2:ℂ)*conj z := by
  have he : z + conj z = (2:ℂ)*z.re := by
    apply Complex.ext <;> simp [two_mul]
  linear_combination -he / 2

lemma oriented.expand (ha : oriented P a) :
    ∃ (u : α → ℂ) (z : ℂ), P u ∧ ‖z‖ = 1 ∧ ∀ x,
      (a x:ℂ) = (z/2)*u x + (conj z/2)*conj (u x) := by
  obtain ⟨u,z,hu,hz,rfl⟩ := ha
  refine ⟨u,z,hu,hz,fun x => ?_⟩
  rw [expand_real,map_mul]
  ring

lemma correlation_bound {H : α → ℝ} (hu : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    correlation s u H ≤ avg s (fun x => |H x|) := by
  apply (cavg.norm_le_avg _ _).trans
  apply avg.mono
  intro x hx
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right (hu x hx) (abs_nonneg _)).trans_eq (one_mul _)

lemma Model.residual (D : Model s M θ (oriented P) (Quiet s P θ) f)
    (hp : P u) (hu : ∀ x ∈ s, ‖u x‖ ≤ 1) :
    correlation s u (fun x => f x - sumAt θ D.g x) ≤ θ + 1/(2*M) := by
  have he : (fun x => f x - sumAt θ D.g x) = fun x => D.H x + D.R x := by
    funext x
    linarith only [D.spec x]
  rw [he,correlation]
  simp only [Complex.ofReal_add,mul_add,cavg.add]
  exact (norm_add_le _ _).trans (add_le_add (D.small u hp)
    ((correlation_bound hu).trans D.error))

end DP
end FourTerm
