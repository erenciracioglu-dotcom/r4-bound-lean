module

public import FourTermBound.DVCXMax

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
variable {a b m : ℕ} {L C : ℝ}

namespace Judge

variable (J : Judge a b)

/-- The difference of the two output measures is controlled on every joint test. -/
def JointBound (ε : ℝ) : Prop :=
  ∀ f : Trial a b, Allowed f → Integrable (J.value f) volume ∧
    (∫ y, J.value f y) ≤ ε

lemma finite_max {α : Type} (s : Finset α) (g : α → Vec a → ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hg : ∀ i ∈ s, Profile J C L (g i)) :
    ∃ D, Profile J C L D ∧ (∀ y, 0 ≤ D y) ∧ ∀ i ∈ s, ∀ y, |g i y| ≤ D y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0,Profile.zero hC hL,fun _ => le_rfl,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨D,hD,h₀,h⟩ := ih fun j hj => hg j (mem_insert_of_mem hj)
    have hi := hg i (mem_insert_self _ _)
    have hp := (hi.join hi.neg hL).join hD hL
    refine ⟨_,hp,fun y => (h₀ y).trans (le_max_right _ _),?_⟩
    intro j hj y
    rcases mem_insert.mp hj with e|e
    · subst j
      rw [abs_eq_max_neg]
      exact le_max_left _ _
    exact (h j e y).trans (le_max_right _ _)

theorem envelope {α : Type} (s : Finset α) (g : α → Vec a → ℝ)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hg : ∀ i ∈ s, Profile J C L (g i))
    {ε : ℝ} (h : J.JointBound ε) :
    ∃ D : Vec a → ℝ, (∀ y, 0 ≤ D y) ∧ (∀ y, D y ≤ C) ∧ Lip D L ∧
      Integrable D volume ∧ (∫ y, D y) ≤ ε ∧ ∀ i ∈ s, ∀ y, |g i y| ≤ D y := by
  obtain ⟨D,hD,h₀,hs⟩ := J.finite_max s g hC hL hg
  obtain ⟨F,hF,e⟩ := hD.signed
  have ht := h F hF
  rw [e] at ht
  exact ⟨D,h₀,fun y => (le_abs_self _).trans (hD.cap y),hD.lip,ht.1,ht.2,hs⟩

end Judge
end CX
end FourTerm
