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

/-- A scalar DP expansion. We count the number of complex terms as
well as the total absolute coefficient weight. -/
def Mixture (A : Chart p w U) (r l : ℝ) (g : Pt I.n → ℂ) : Prop :=
  ∃ (m : ℕ) (c : Fin m → ℂ) (τ : Fin m → Pt I.n → ℂ),
    (m:ℝ)+(∑ i, ‖c i‖) ≤ l ∧ (∀ i, Twist A r (τ i)) ∧ ∀ x, g x = ∑ i, c i * τ i x

lemma Mixture.pack {ι : Type} [Fintype ι] (c : ι → ℂ) (τ : ι → Pt I.n → ℂ)
    (hc : (Fintype.card ι:ℝ)+(∑ i, ‖c i‖) ≤ s) (ht : ∀ i, Twist A r (τ i))
    (he : ∀ x, g x = ∑ i, c i * τ i x) : Mixture A r s g := by
  let e := (Fintype.equivFin ι).symm
  refine ⟨_,c ∘ e,τ ∘ e,?_,fun i => ht (e i),?_⟩
  · simp only [Function.comp_apply,e.sum_comp (fun i => ‖c i‖)]
    exact hc
  intro x
  exact (he x).trans (e.sum_comp (fun i => c i * τ i x)).symm

lemma Mixture.pair (h₁ : Mixture A r l₁ g₁) (h₂ : Mixture A r l₂ g₂)
    (z : ℂ) (hz : ‖z‖ = 1) (hs : l₁+l₂ ≤ s) :
    Mixture A r s (fun x => g₁ x + z*g₂ x) := by
  obtain ⟨m,c,u,hc,hu,he⟩ := h₁
  obtain ⟨n,d,v,hd,hv,hf⟩ := h₂
  apply Mixture.pack (Sum.elim c (fun i => z*d i)) (Sum.elim u v)
  · simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,norm_mul,hz,one_mul]
    linarith only [hc,hd,hs]
  · rintro (i|i)
    · exact hu i
    · exact hv i
  intro x
  simp only [he x,hf x,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_sum,mul_assoc]

lemma Mixture.cap (h : Mixture A r s g) (x) (hx : x ∈ I.sites) : ‖g x‖ ≤ s := by
  obtain ⟨m,c,u,hc,hu,he⟩ := h
  rw [he]
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hc)
  exact sum_le_sum fun i _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) ((hu i).1 x hx)

end LiftLaw
end DN
end FourTerm
