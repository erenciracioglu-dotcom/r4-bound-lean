module

public import FourTermBound.DVTwistPrice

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


def Within (A : Chart p w U) (r s ε : ℝ) (K : Pt I.n → ℂ) :=
  ∃ u, Price A r s u ∧ ∀ x ∈ I.sites, ‖K x-u x‖ ≤ ε

namespace Within
variable {ε' : ℝ}

lemma raise (h : Within A r s ε K) (hr : r ≤ b) (hs : s ≤ l₁) (he : ε ≤ ε') :
    Within A b l₁ ε' K := by
  obtain ⟨u,hu,hv⟩ := h
  refine ⟨u,?_,fun x hx => (hv x hx).trans he⟩
  intro g q hq hh
  exact ((hu.raise hs) g q hq (fun τ hτ => hh τ (hτ.enlarge hr)))

lemma scale (h : Within A r s ε K) (z : ℂ) :
    Within A r (‖z‖*s) (‖z‖*ε) (fun x => z*K x) := by
  obtain ⟨u,hu,hv⟩ := h
  refine ⟨_,hu.scale z,?_⟩
  intro x hx
  rw [← mul_sub,norm_mul]
  exact mul_le_mul_of_nonneg_left (hv x hx) (norm_nonneg _)

lemma total {ι : Type} (S : Finset ι) {c e : ι → ℝ} {K : ι → Pt I.n → ℂ}
    (h : ∀ i, Within A r (c i) (e i) (K i)) :
    Within A r (∑ i ∈ S, c i) (∑ i ∈ S, e i) (fun x => ∑ i ∈ S, K i x) := by
  unfold Within at h
  choose v hv he using h
  refine ⟨_,price_sum S (fun i _ => hv i),?_⟩
  intro x hx
  rw [← sum_sub_distrib]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i _ => he i x hx)

lemma count {ι : Type} [Fintype ι] {K : ι → Pt I.n → ℂ}
    (h : ∀ i, Within A r s ε (K i)) :
    Within A r (Fintype.card ι*s) (Fintype.card ι*ε) (fun x => ∑ i, K i x) := by
  simpa only [sum_const,card_univ,nsmul_eq_mul] using
    total (c:=fun _ => s) (e:=fun _ => ε) univ h

end Within
end ScalarWeight
end LiftLaw
end DN
end FourTerm
