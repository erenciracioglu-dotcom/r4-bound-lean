module

public import FourTermBound.DVDFLeaf

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DE.Branch
namespace DF
variable {I J : Box} {n m d k N D q : ℕ} {a b c u : ℝ}
  {V : Progressions I.n} {o p : Pt I.n} {F : Test d k} {g : Orbit I.n d k}

open DI DI.Sample
attribute [local irreducible] npowRec

variable {U : Fin I.n → ℕ} {W : Progressions I.n} {A : Item}
  {f s r : Pt I.n → ℝ} {G : Orbit I.n A.d A.k}

variable {ask : ℕ → ℕ → Prop} {S : Progressions J.n} {t : ℕ}


/-- All the site inequalities required after fixing a leaf, including
the option of fixing more prime coordinates. -/
structure Local (V : Progressions n) (b c u : ℝ) (s r : Pt n → ℝ)
    (ask : ℕ → ℕ → Prop) (D : ℕ) (o : Pt n) : Prop where
  regular : Regular V.box (refScale b) ask (fun z => r (V.point z)) D o
  now : Caps b c u (mean V r D o) (mean V s D o) (mean V r D o)
  later : ∀ q, Allowed (refScale b) ask D q → ∀ p, Matches D p o →
      Caps b c u (mean V r D o) (mean V s (D*q) p) (mean V r (D*q) p)

/-- The deterministic part of the comparison, before changing probability laws. -/
def Control (I : Box) (b c u : ℝ) (s r : Pt I.n → ℝ) :=
  (∀ x ∈ I.sites, 0 ≤ s x ∧ s x ≤ r x ∧ r x ≤ 1) ∧
  ∀ V, Physical I b V → ∀ ask (D : ℕ), 0 < D → (D:ℝ) ≤ exp (refScale b^6) → ∀ o,
    DE.Branch.Tree V.box (refScale b) ask (Local V b c u s r ask) D o (depth (refScale b))

lemma map_tree {r s : ℕ → Pt I.n → Prop} (h : ∀ D o, r D o → s D o)
    (ht : DE.Branch.Tree I b ask r D o t) : DE.Branch.Tree I b ask s D o t := by
  induction ht with
  | stop hr => exact .stop (h _ _ hr)
  | split hq _ ih => exact .split hq ih

lemma Prepared.tree_caps (h : Prepared I b u s r) (hv : Physical I b V)
    (hb : 100 ≤ b) (hc : 0 < c) (hc' : c ≤ 1) (hu : exp (-scalarCost b) ≤ u)
    (ht : DE.Branch.Tree V.box (refScale b) ask
      (Regular V.box (refScale b) ask (fun z => r (V.point z))) D o t) :
    DE.Branch.Tree V.box (refScale b) ask (Local V b c u s r ask) D o t := by
  refine map_tree (I:=V.box) ?_ ht
  intro D' o' hr
  obtain ⟨h₁,h₂⟩ := h.leaf hv hb hc hc' hu hr
  exact ⟨hr,h₁,h₂⟩

lemma Prepared.control (h : Prepared I b u s r)
    (hb : 100 ≤ b) (hc : 0 < c) (hc' : c ≤ 1) (hu : exp (-scalarCost b) ≤ u) :
    Control I b c u s r :=
  ⟨h.cap,fun V hv ask D hd hh o => h.tree_caps hv hb hc hc' hu (h.tree V hv ask D hd hh o)⟩

end DF
end FourTerm
