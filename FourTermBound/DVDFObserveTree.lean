module

public import FourTermBound.DVDFLabelCount

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open Tensor Tensor.Peel DE.Branch DI DI.Sample
variable {V : Progressions n} {a d : Pt n → ℝ} {l c v : ℝ}

attribute [local irreducible] npowRec

variable {Ξ δ : Type} [DecidableEq δ] [Fintype β]
  {P : Link (Pt n) Ξ β (Pt n) δ} {g : Ξ → ℝ}

/-- The site side uses the coordinates before translation by V.point. -/
structure Chart (P : Link (Pt n) Ξ β (Pt n) δ) (L : β → ℕ) (V : Progressions n) (B : ℝ) : Prop where
  family : Family L B
  initial : P.Initial B
  law : P.μ = sites n L
  read : P.X = observation L
  actual : P.m = uniform V.box.sites

theorem Chart.at_leaf (h : Chart P L V (scalarCost b)) (hb : 100 ≤ b)
    (hg : admissible P.n g) (hc : Link.Budget (scalarCost b) c l)
    (ha : admissible (uniform V.box.sites) (weight V a))
    (hd : admissible (uniform V.box.sites) (weight V d))
    (ht : t ⊆ P.s) (hf : P.Free (scalarCost b) t) (hp : Encodes L t w p)
    (hr : Local V b c l a d (ask L (scalarCost b) P.s) (period L t) p) :
    P.goal (weight V a) (weight V d) g (scalarCost b) c l t w := by
  have hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms := by rw [h.law]; exact hp.valid h.family.toSystem
  apply h.initial.leaf hf ht (h.family.leaf_count hb hr) hw hg hc
    (v:=mean V d (period L t) p)
  rw [h.law,h.read,h.actual]
  exact h.family.bench hb hp hr ha hd

theorem Chart.tree (h : Chart P L V (scalarCost b)) (hb : 100 ≤ b)
    (hg : admissible P.n g) (hc : Link.Budget (scalarCost b) c l)
    (ha : admissible (uniform V.box.sites) (weight V a))
    (hd : admissible (uniform V.box.sites) (weight V d))
    {p : Pt V.box.n} (hr : DE.Branch.Tree V.box (refScale b) (ask L (scalarCost b) P.s)
      (Local V b c l a d (ask L (scalarCost b) P.s)) D p r)
    (he : D = period L t) (ht : t ⊆ P.s) (hf : P.Free (scalarCost b) t)
    (hp : Encodes L t w p) :
    P.goal (weight V a) (weight V d) g (scalarCost b) c l t w := by
  induction hr generalizing t w with
  | stop hr =>
    subst_vars
    exact h.at_leaf hb hg hc ha hd ht hf hp hr
  | @split D r q p hq _ ih =>
    subst D
    obtain ⟨u,hu,_,rfl⟩ := h.family.read hq
    apply h.initial.join hu
    intro y hy
    rw [h.law] at hy
    obtain ⟨o,ho,hh⟩ := h.family.extend hp hu (y:=y) hy
    refine ih o ho (period_union L hu).symm (union_subset ht (hu.trans sdiff_subset)) ?_ hh
    intro i hi
    obtain ⟨hs,hn⟩ := mem_sdiff.mp hi
    exact hf i (mem_sdiff.mpr ⟨hs,fun he => hn (mem_union_left _ he)⟩)


end DF.Residues
end FourTerm
