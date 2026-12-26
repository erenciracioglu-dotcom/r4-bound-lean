module

public import FourTermBound.DVDFPairSubsets

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor.Link
variable {β : Type} [DecidableEq β] {s t u v : Finset β} {r : ℕ}

open Function

def vector {k : ℕ} (t : Finset β) (h : t.card = k) (i : Fin k) : β :=
  ((equivFinOfCardEq h).symm i).val

def ordering (s : Finset β) (k : ℕ) (u : Fin k → β) : Prop :=
  ∃ t ⊆ s, ∃ h : t.card = k, u = vector t h

omit [DecidableEq β] in
lemma vector_inj {k : ℕ} (h : t.card = k) : Injective (vector t h) :=
  fun _ _ he => (equivFinOfCardEq h).symm.injective (Subtype.ext he)

lemma vector_image {k : ℕ} (h : t.card = k) : univ.image (vector t h) = t := by
  ext i
  rw [mem_image]
  constructor
  · rintro ⟨j,_,rfl⟩
    exact ((equivFinOfCardEq h).symm j).property
  intro hi
  refine ⟨equivFinOfCardEq h ⟨i,hi⟩,mem_univ _,?_⟩
  simp [vector]

omit [DecidableEq β] in
lemma ordering_legal (s : Finset β) (k : ℕ) : legal s (ordering s k) := by
  rintro v ⟨t,ht,he,rfl⟩
  exact ⟨vector_inj he,fun i => ht ((equivFinOfCardEq he).symm i).property⟩

lemma ordering_unique (s : Finset β) (k : ℕ) : Unique (ordering s k) := by
  rintro v u ⟨t,ht,he,rfl⟩ ⟨a,ha,hf,rfl⟩ hh
  rw [vector_image,vector_image] at hh
  subst a
  rfl

lemma canonical {Ω Ξ α δ : Type} (P : Link Ω Ξ β α δ) (hh : P.H = ordering P.s) :
    Lists P := by
  constructor
  · rw [hh]
    exact ordering_legal _
  · rw [hh]
    exact ordering_unique _
  intro k t ht he
  rw [hh]
  exact ⟨vector t he,⟨t,ht,he,rfl⟩,vector_image he⟩


end DF.Tensor.Link
end FourTerm
