module

public import FourTermBound.DVDFPairExpansion

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

/-- Exactly one ordering per subset of the free labels. -/
structure Lists (P : Link Ω Ξ β α δ) : Prop where
  inj : ∀ k, legal P.s (P.H k)
  unique : ∀ k, Unique (P.H k)
  covers : ∀ k (t : Finset β), t ⊆ P.s → t.card = k →
    ∃ v : Fin k → β, P.H k v ∧ univ.image v = t

omit [Fintype β] in
lemma Lists.cut (h : Lists P) (t : Finset β) (w : β → α) (y : β → δ) :
    Lists (P.cut t w y) := by
  constructor
  · intro k v hv
    obtain ⟨ha,hb⟩ := h.inj k v hv.1
    exact ⟨ha,fun i => mem_sdiff.mpr ⟨hb i,hv.2 i⟩⟩
  · intro k v u hv hu
    exact h.unique k v u hv.1 hu.1
  intro k s hs he
  change s ⊆ P.s \ t at hs
  obtain ⟨u,hu,hh⟩ := h.covers k s (hs.trans sdiff_subset) he
  refine ⟨u,⟨hu,fun i => ?_⟩,hh⟩
  exact (mem_sdiff.mp (hs (hh ▸ mem_image_of_mem _ (mem_univ i)))).2

lemma Lists.order (h : Lists P) (a : Ω → ℝ) (b : Ξ → ℝ) (k : ℕ)
    (F : ℝ → ℝ) (hf : F 0 = 0) :
    ∑ v, F (P.contribution a b k v) =
      ∑ t ∈ powersetCard k P.s, F (P.localTerm t a b) := by
  let G (v : Fin k → β) := F (term P.μ P.ν P.K P.m P.X a P.n P.Y b P.z P.y v)
  have ht v : F (P.contribution a b k v) = if P.H k v then G v else 0 := by
    by_cases hv : P.H k v <;> simp only [contribution,hv,ite_true,ite_false,G,hf]
  simp_rw [ht]
  rw [← sum_filter]
  apply sum_bij (fun v _ => univ.image v)
  · intro v hv
    obtain ⟨he,hs⟩ := h.inj _ _ (mem_filter.mp hv).2
    rw [mem_powersetCard,card_image_of_injective _ he,card_univ,Fintype.card_fin]
    exact ⟨image_subset_iff.mpr fun i _ => hs i,rfl⟩
  · intro v hv u hu
    exact h.unique _ _ _ (mem_filter.mp hv).2 (mem_filter.mp hu).2
  · intro t ht
    obtain ⟨hs,he⟩ := mem_powersetCard.mp ht
    obtain ⟨v,hv,hh⟩ := h.covers _ _ hs he
    exact ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,hh⟩
  intro v hv
  exact congrArg F (term_formula _ _ _ (h.inj _ _ (mem_filter.mp hv).2).1)


end Link
end DF.Tensor
end FourTerm
