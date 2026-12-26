module

public import FourTermBound.DVDFRepeated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Function
namespace DF.Tensor
variable {ε β : Type} {p : ε → β}

def rep (p : ε → β) (b : β) (h : ∃ i, p i = b) : ε := Classical.choose h

def pattern (p : ε → β) (i : ε) : ε := rep p (p i) ⟨i,rfl⟩

lemma rep_value (p : ε → β) (i : ε) : p (pattern p i) = p i :=
  Classical.choose_spec (show ∃ j, p j = p i from ⟨i,rfl⟩)

lemma match_pattern (p : ε → β) (i j : ε) : pattern p i = pattern p j ↔ p i = p j := by
  constructor
  · intro he
    exact (rep_value p i).symm.trans ((congrArg p he).trans (rep_value p j))
  intro he
  unfold pattern
  congr 1

variable [Fintype ε] [DecidableEq ε] {ρ : ε → ε}

def blocks (ρ : ε → ε) : Finset ε := univ.image ρ
def block (ρ : ε → ε) (i : ε) : ↥(blocks ρ) := ⟨ρ i,mem_image_of_mem _ (mem_univ i)⟩

lemma covers (ρ : ε → ε) : Surjective (block ρ) := by
  intro a
  obtain ⟨i,_,he⟩ := mem_image.mp a.property
  exact ⟨i,Subtype.ext he⟩

def labels (ρ : ε → ε) (p : ε → β) (a : ↥(blocks ρ)) : β := p a.val

lemma labels_block (h : pattern p = ρ) : labels ρ p ∘ block ρ = p := by
  subst ρ
  exact funext (rep_value p)

lemma labels_inj (h : pattern p = ρ) : Injective (labels ρ p) := by
  intro a b
  obtain ⟨i,rfl⟩ := covers ρ a
  obtain ⟨j,rfl⟩ := covers ρ b
  intro he
  change (labels ρ p ∘ block ρ) i = (labels ρ p ∘ block ρ) j at he
  rw [labels_block h] at he
  apply Subtype.ext
  change ρ i = ρ j
  rw [← h,match_pattern]
  exact he

lemma labels_unique : Set.InjOn (labels (β:=β) ρ) {p | pattern p = ρ} := by
  intro p hp q hq he
  exact (labels_block hp).symm.trans ((congrArg (fun v => v ∘ block ρ) he).trans (labels_block hq))

end DF.Tensor
end FourTerm
