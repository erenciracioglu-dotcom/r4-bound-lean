module

public import FourTermBound.DVDFChannelLaws
public import FourTermBound.DVDFSplitFormula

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

variable {s u : Finset β} {i : β}

structure Coupled (P : Link Ω Ξ β α δ) : Prop where
  lists : Lists P
  channels : ∀ i ∈ P.s, Channel (P.μ i) (P.ν i) (P.K i)
  sites : ∀ x ∈ P.m.atoms, ∀ i ∈ P.s, P.X x i ∈ (P.μ i).atoms
  paths : ∀ q ∈ P.n.atoms, ∀ i ∈ P.s, P.Y q i ∈ (P.ν i).atoms

omit [Fintype β] in
lemma Coupled.cut (h : Coupled P) (t : Finset β) (w : β → α) (y : β → δ) :
    Coupled (P.cut t w y) := by
  refine ⟨h.lists.cut t w y,?_,?_,?_⟩
  · intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    simp only [Link.cut,pin,hn,ite_false]
    exact h.channels _ hs
  · intro x hx i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    simp only [Link.cut,pin,hn,ite_false]
    exact h.sites _ hx _ hs
  intro q hq i hi
  obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
  simp only [Link.cut,pin,hn,ite_false]
  exact h.paths _ hq _ hs

def density (P : Link Ω Ξ β α δ) (t : Finset β) (w : β → α) (y : β → δ) :=
  ∏ i ∈ t, (P.entryAt i (w i) (y i)+1)

omit [Fintype β] [DecidableEq β] in
lemma density_sum (P : Link Ω Ξ β α δ) (t : Finset β) (w : β → α) (y : β → δ) :
    P.density t w y = ∑ u ∈ t.powerset, P.inside u w y := prod_add_one _

omit [Fintype β] in
lemma Coupled.density_nonneg (h : Coupled P) (ht : t ⊆ P.s)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
    0 ≤ P.density t w y :=
  prod_nonneg fun i hi => (h.channels _ (ht hi)).nonneg (hw i hi) (hy i hi)

omit [Fintype β] in
lemma Coupled.sum_site (h : Coupled P) (ht : t ⊆ P.s)
    (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
    total P.μ t (fun w => P.density t w y) P.z = 1 := by
  unfold density
  rw [factor_sum P.μ t (fun i x => P.entryAt i x (y i)+1)]
  apply prod_eq_one
  intro i hi
  have he := h.channels i (ht hi)
  exact (equality _ (fun x hx => he.read hx (hy i hi))).trans (he.sum_site (hy i hi))

omit [Fintype β] in
lemma Coupled.sum_path (h : Coupled P) (ht : t ⊆ P.s)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) :
    total P.ν t (fun y => P.density t w y) P.y = 1 := by
  unfold density
  rw [factor_sum P.ν t (fun i y => P.entryAt i (w i) y+1)]
  apply prod_eq_one
  intro i hi
  have he := h.channels i (ht hi)
  exact (equality _ (fun y hy => he.read (hw i hi) hy)).trans (he.sum_path (hw i hi))


end Link
end DF.Tensor
end FourTerm
