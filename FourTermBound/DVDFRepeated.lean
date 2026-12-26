module

public import FourTermBound.DVDFExpectation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ : Type} {s t u : Finset β} {x y : β} {z : β → α}
  {f g : (β → α) → ℝ} {M : ℝ} {i j : γ} {J : Finset γ}

variable [DecidableEq β] {μ : β → Measure α}

variable {S : γ → Finset β} {A : γ → (β → α) → ℝ}

def Many (s : Finset β) (J : Finset γ) (S : γ → Finset β) : Prop :=
  ∀ x ∈ s, ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ x ∈ S i ∧ x ∈ S j

def Two (x : β) (J : Finset γ) (S : γ → Finset β) : Prop :=
  ∃ i ∈ J, ∃ j ∈ J, i ≠ j ∧ x ∈ S i ∧ x ∈ S j ∧
    ∀ k ∈ J, x ∈ S k → k = i ∨ k = j

lemma Many.remove (h : Many s J S) (x : β) :
    Many (s.erase x) J (fun i => (S i).erase x) := by
  intro y hy
  obtain ⟨hne,ht⟩ := mem_erase.mp hy
  obtain ⟨i,hi,j,hj,he,hu,hv⟩ := h y ht
  exact ⟨i,hi,j,hj,he,mem_erase.mpr ⟨hne,hu⟩,mem_erase.mpr ⟨hne,hv⟩⟩

variable [DecidableEq γ]

omit [DecidableEq β] in
lemma Many.drop (h : Many s J S) (he : ¬∃ x ∈ s, Two x J S) (a : γ) :
    Many s (J.erase a) S := by
  intro x hx
  obtain ⟨i,hi,j,hj,hij,hu,hv⟩ := h x hx
  have hh : ¬ ∀ k ∈ J, x ∈ S k → k = i ∨ k = j :=
    fun ht => he ⟨x,hx,i,hi,j,hj,hij,hu,hv,ht⟩
  push Not at hh
  obtain ⟨k,hk,hw,hki,hkj⟩ := hh
  by_cases h₁ : i = a
  · subst a
    exact ⟨j,mem_erase.mpr ⟨hij.symm,hj⟩,k,mem_erase.mpr ⟨hki,hk⟩,hkj.symm,hv,hw⟩
  by_cases h₂ : j = a
  · subst a
    exact ⟨i,mem_erase.mpr ⟨hij,hi⟩,k,mem_erase.mpr ⟨hkj,hk⟩,hki.symm,hu,hw⟩
  exact ⟨i,mem_erase.mpr ⟨h₁,hi⟩,j,mem_erase.mpr ⟨h₂,hj⟩,hij,hu,hv⟩

lemma extract (hi : i ∈ J) (hj : j ∈ J) (he : i ≠ j) (f : γ → ℝ) :
    ∏ k ∈ J, f k = (∏ k ∈ (J.erase i).erase j, f k) * (f i*f j) := by
  rw [← mul_prod_erase J f hi,← mul_prod_erase (J.erase i) f (mem_erase.mpr ⟨he.symm,hj⟩)]
  ring

end DF.Tensor
end FourTerm
