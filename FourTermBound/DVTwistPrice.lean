module

public import FourTermBound.DVSiteMixture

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

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

namespace ScalarWeight
variable {K K₀ K₁ K₂ : Pt I.n → ℂ} {ε : ℝ}

def TestsAt (A : Chart p w U) (r : ℝ) (g : Pt I.n → ℂ) (ε : ℝ) : Prop :=
  ∀ τ, Twist A r τ → ‖cavg I.sites (fun x => τ x*g x)‖ ≤ ε

/-- The estimate used from a sum of twists of total absolute
coefficient weight at most s. It works also for arbitrary limits. -/
def Price (A : Chart p w U) (r s : ℝ) (K : Pt I.n → ℂ) : Prop :=
  ∀ g ε, 0 ≤ ε → TestsAt A r g ε →
    ‖cavg I.sites (fun x => K x*g x)‖ ≤ s*ε

lemma price_of_test (ht : Twist A r τ) : Price A r 1 τ :=
  fun _ _ _ he => by rw [one_mul];exact he τ ht

lemma Price.scale (hk : Price A r s K) (z : ℂ) :
    Price A r (‖z‖*s) (fun x => z*K x) := by
  intro v e he hv
  simp only [mul_assoc,cavg.mul,norm_mul]
  exact mul_le_mul_of_nonneg_left (hk v e he hv) (norm_nonneg _)

lemma Price.add (h₁ : Price A r l₁ K₁) (h₂ : Price A r l₂ K₂) :
    Price A r (l₁+l₂) (fun x => K₁ x+K₂ x) := by
  intro v e he hv
  simp only [add_mul,cavg.add]
  exact (norm_add_le _ _).trans (add_le_add (h₁ v e he hv) (h₂ v e he hv))

lemma Price.raise (hk : Price A r s K) (hs : s ≤ l₁) :
    Price A r l₁ K := fun v e he hv =>
  (hk v e he hv).trans (mul_le_mul_of_nonneg_right hs he)

lemma price_sum {ι : Type} (S : Finset ι) {v : ι → Pt I.n → ℂ} {z : ι → ℝ}
    (h : ∀ i ∈ S, Price A r (z i) (v i)) :
    Price A r (∑ i ∈ S, z i) (fun x => ∑ i ∈ S, v i x) := by
  intro g e he hg
  have hx : cavg I.sites (fun x => (∑ i ∈ S, v i x)*g x) =
      ∑ i ∈ S, cavg I.sites (fun x => v i x*g x) := by
    simp only [cavg,sum_mul,sum_div]
    rw [sum_comm]
  rw [hx,sum_mul]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => h i hi g e he hg)

lemma of_mixture (h : Mixture A r s g) : Price A r s g := by
  obtain ⟨m,c,u,hc,hu,he⟩ := h
  rw [show g = _ from funext he]
  apply Price.raise (price_sum (z:=fun i => ‖c i‖) univ ?_)
  · exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hc
  intro i _
  simpa only [mul_one] using (price_of_test (hu i)).scale (c i)

end ScalarWeight
end LiftLaw
end DN
end FourTerm
