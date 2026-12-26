module

public import FourTermBound.DVDFPhysical
public import FourTermBound.DVDERegular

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


/-- Actual normalized mean on a physical cell, sampled on a full residue class. -/
def mean (V : Progressions n) (s : Pt n → ℝ) (D : ℕ) (o : Pt n) :=
  avg (fiber V.box D o) (fun z => s (V.point z))

def Dominance (b u : ℝ) (V : Progressions n) (s r : Pt n → ℝ) :=
  ∀ D : ℕ, 0 < D → (D:ℝ) ≤ exp (refScale b^34) → ∀ o,
    mean V s D o - u*mean V r D o ≤ exp (-(scalarCost b^15))

/-- The reference provides the full-class tree and the comparison on
all residues of the required size for each physical cell. -/
structure Prepared (I : Box) (b u : ℝ) (s r : Pt I.n → ℝ) : Prop where
  cap : ∀ x ∈ I.sites, 0 ≤ s x ∧ s x ≤ r x ∧ r x ≤ 1
  dominates : ∀ V, Physical I b V → Dominance b u V s r
  tree : ∀ V, Physical I b V → ∀ ask (D : ℕ), 0 < D → (D:ℝ) ≤ exp (refScale b^6) → ∀ o,
    DE.Branch.Tree V.box (refScale b) ask (Regular V.box (refScale b) ask
      (fun z => r (V.point z))) D o (depth (refScale b))

lemma Physical.dominates (h : Physical I b V) (hr : Ranges I J N U b)
    (hl : b^5000000 ≤ log N)
    (ha : ∀ W : Progressions I.n, Slice (scalarCost b^15) I W →
      A.score W (fun z => f z-u) G ≤ exp (-(scalarCost b^15))) :
    Dominance b u V (fun x => f x * G.test A.F x) (G.test A.F) := by
  intro D hd hc o
  obtain ⟨W,hw,_,he⟩ := (h.setting hr hl).full_slice hd hc o
  have ht := ha _ (h.slice hr.large hw)
  rw [Item.score,lift_mean h.unit,he] at ht
  simp only [sub_mul,avg.sub,avg.mul] at ht
  exact ht

theorem prepare (hr : Ranges I J N U b) (hl : b^5000000 ≤ log N)
    (hf : ∀ x ∈ I.sites, 0 ≤ f x ∧ f x ≤ 1) (hg : Data A.F b)
    (ha : ∀ W : Progressions I.n, Slice (scalarCost b^15) I W →
      A.score W (fun z => f z-u) G ≤ exp (-(scalarCost b^15))) :
    Prepared I b u (fun x => f x * G.test A.F x) (G.test A.F) := by
  refine ⟨?_,fun _ h => h.dominates hr hl ha,?_⟩
  · intro x hx
    have ht : 0 ≤ G.test A.F x ∧ G.test A.F x ≤ 1 := A.F.cap _ _
    exact ⟨mul_nonneg (hf x hx).1 ht.1,mul_le_of_le_one_left ht.1 (hf x hx).2,ht.2⟩
  intro V hv ask D hd hc o
  exact DE.Branch.regular (hv.setting hr hl) (hg.increase (data_scale hr.large))
    (V.reindex G) ask hd hc o

end DF
end FourTerm
