module

public import FourTermBound.DVAfterCX
public import FourTermBound.DVOuterDecode
public import FourTermBound.DVOuterBound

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

def BeforeOuter (M : Modular O) (f : Pt I.n → ℝ) : Prop :=
  (∀ i ∈ I.sites, |f i| ≤ 1) ∧ Strips S ∧ OutputComparison O ∧
  ∃ R : RealSection O,
    threshold (B p) S.μ / 5 ≤ forecast M f (R.original M) ∧
    Disintegrates R.law R.out R.fiber ∧ R.FiberLip ∧
    Nonempty (RealOutputs R) ∧ Nonempty (Outer R M)

end DT

def ToOuter (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeOuter M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToOuter.listed (h : ToOuter C c δ) : ToListed C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,hr,⟨A⟩,⟨D⟩⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,hf,ht,hc,R,h,hK,D.left_bound call A,hr,⟨D.listed A⟩⟩

theorem outer_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToOuter C c δ) : Claim :=
  listed_after_cx hC hc hc' hδ hδ' forward.listed

end FourTerm
