module

public import FourTermBound.DVCXUse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

open CX


def BeforeListed (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ R : RealSection O,
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ R.LeftBound M ∧ R.FiberLip ∧ Nonempty (Listed R M)

end DT

def ToListed (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeListed M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToListed.regular (h : ToListed C c δ) (hs : CX.Translation) : ToRegular C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,hl,hr,⟨L⟩⟩ := h _ _ _ _ _ _ _ call
  obtain ⟨W,hw,hs⟩ := L.usable call hg hs
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,R,W,h,hK,hl,hr,hw,hs⟩

theorem listed_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (cx : CX.Translation) (forward : ToListed C c δ) : Claim :=
  before_regular_conditional hC hc hc' hδ hδ' (forward.regular cx)

end FourTerm
