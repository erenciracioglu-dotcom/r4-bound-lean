module

public import FourTermBound.DVFiniteTransform

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG
variable {G : Type} [AddCommGroup G] [Fintype G]



variable {α β : Type} {s : Finset α} {t : Finset β} {v : β → α → G} {δ L ε : ℝ}

def differences (s : Finset α) (t : Finset β) (v : β → α → G) (F : G → ℝ) :=
  avg s fun i => avg s fun j => avg t fun z => F (v z i - v z j)

/-- Outside an exceptional part of mass at most δ the difference
distribution has density at most L with respect to the uniform law. -/
def Spread (s : Finset α) (t : Finset β) (v : β → α → G) (δ L : ℝ) :=
  ∃ ρ : G → ℝ, (∀ x, 0 ≤ ρ x ∧ ρ x ≤ L) ∧
    ∀ F : G → ℝ, (∀ x, F x ≤ 1) →
      differences s t v F ≤ δ + avg univ (fun x => ρ x * F x)

lemma Spread.positive (h : Spread s t v δ L) : 0 ≤ L := by
  obtain ⟨ρ,hρ,_⟩ := h
  exact (hρ 0).1.trans (hρ 0).2

lemma Spread.nonnegative (h : Spread s t v δ L) (F : G → ℝ)
    (hF : ∀ x, 0 ≤ F x) (hF' : ∀ x, F x ≤ 1) :
    differences s t v F ≤ δ + L * avg univ F := by
  obtain ⟨ρ,hρ,he⟩ := h
  rw [← avg.mul]
  exact (he F hF').trans (add_le_add_right (avg.mono fun x _ =>
    mul_le_mul_of_nonneg_right (hρ x).2 (hF x)) _)

lemma Spread.character (h : Spread s t v δ L) (C : Pairing G) :
    ∃ u : G → ℝ, (∑ ξ, (u ξ)^2) ≤ L^2 ∧ ∀ ξ,
      differences s t v (fun x => (C.χ ξ x).re) ≤ δ + u ξ := by
  obtain ⟨ρ,hρ,he⟩ := h
  let f := fun x => (ρ x:ℂ)
  refine ⟨fun ξ => ‖C.coeff f ξ‖,?_,fun ξ => ?_⟩
  · rw [← C.parseval]
    apply avg.bound univ_nonempty
    intro x _
    unfold f
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hρ x).1]
    exact pow_le_pow_left₀ (hρ x).1 (hρ x).2 _
  apply (he _ (fun x => (Complex.re_le_norm _).trans (C.norm ξ x).le)).trans
  have hc := Complex.re_le_norm (C.coeff f ξ)
  rw [Pairing.coeff,cavg.re] at hc
  simp only [f,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_re,
    zero_mul,sub_zero] at hc
  exact add_le_add_right hc _

end DG
end FourTerm
