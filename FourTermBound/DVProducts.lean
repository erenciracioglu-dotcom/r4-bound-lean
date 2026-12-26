module

public import FourTermBound.DVRawReal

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

def BeforeProducts (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ W : RawReal O, ∀ h : RealSize p O.a,
    threshold (B p) S.μ / 5 ≤ forecast M f ((W.real h).original M) ∧
    Nonempty (Outer (W.real h) M)

end DT

def ToProducts (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeProducts M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToProducts.explicit (h : ToProducts C c δ) : ToExplicit C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,W,hw⟩ := h _ _ _ _ _ _ _ call
  have hs := DT.enough_pairs call O hg
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,W.real hs,(hw hs).1,⟨W.expl hs⟩,⟨W.outputs hs⟩,(hw hs).2⟩

theorem products_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToProducts C c δ) : Claim :=
  explicit_conditional hC hc hc' hδ hδ' forward.explicit

end FourTerm
