module

public import FourTermBound.DVDMWalls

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

def BeforeCentered (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ U.W.mem S.b ∧ OutputComparison O ∧
  ∃ W : RawReal O, ∀ h : RealSize p O.a,
    threshold (B p) S.μ / 5 ≤ forecast M f ((W.real h).original M) ∧
    Nonempty (Outer (W.real h) M)

end DT

def ToCentered (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeCentered M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToCentered.products (h : ToCentered C c δ) : ToProducts C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,W,hw⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,hf,S.strips call ht,hc,W,hw⟩

theorem centered_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToCentered C c δ) : Claim :=
  products_conditional hC hc hc' hδ hδ' forward.products

end FourTerm
