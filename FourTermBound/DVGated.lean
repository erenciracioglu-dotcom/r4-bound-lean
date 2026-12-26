module

public import FourTermBound.DVComparison
public import FourTermBound.DVResidueGate
public import FourTermBound.DVSetup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
attribute [local irreducible] B T P

namespace DT
variable {p d d₀ k₀ C : ℕ} {w g t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

/-- One choice of all auxiliary labels in DT §4. The original actual inputs
and all site variables are still averaged with the arithmetic test in place. -/
def GatedScore (S : Setup p w U d₀ k₀) (a : Pt I.n → ℝ) : Prop :=
  ∃ (W : Vec I.n → Vec d → ℝ) (D : Fin k₀ → Vec d) (G : Pt S.s → Joint I.n S.n d₀ k₀)
    (q : ℕ) (gate : Gate I.n d S.s S.n),
    MaskBounds W (dtLip (B p)) ∧ 0 < q ∧ (q:ℝ) ≤ exp (B p^200) ∧
    S.μ * exp (-(B p^210)) ≤ mean I.sites S.J S.V
      (gated (S.V.step*q) S.beta gate (S.field a W D G))

theorem GatedScore.reduce {S : Setup p w U d₀ k₀}
    (h : GatedScore S (fun i => f i-g)) (call : Call p C δ w t I f U) :
    DTScore p w g I f U d₀ k₀ (S.n+S.s) := by
  obtain ⟨W,D,G,q,gate,hW,hq,hq',hs⟩ := h
  obtain ⟨J,V,m,r,t',hJ,hV,hm,hm',ha⟩ :=
    extract S.big S.small S.step hq hq' call.forecast.large call.combined S.μ_pos hs
  refine ⟨S.b,S.μ,S.a,S.n,S.h,S.s,S.R,V,S.N,S.L,J,S.M,S.F,G,S.H,S.e,S.A,S.e',W,D,m,r,t',
    S.count,rfl,hV,S.above,hJ,S.below,S.data,hm,hm',hW,S.coord,S.lip,S.coord',S.lip',S.mass,
    S.upper,?_⟩
  exact ha.le.trans_eq (avg.congr fun i _ => S.field_mean (fun x => f x-g) W D G J V m r t' i)

end DT

def ToGate (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (d₀ k₀ : ℕ) (S : DT.Setup p w U d₀ k₀),
      GroupSize C t d₀ k₀ ∧ DT.GatedScore S (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToGate.toDT (h : ToGate C c δ) : ToDT C c δ := by
  intro p w t I f d U call
  obtain ⟨d₀,k₀,S,hg,hs⟩ := h _ _ _ _ _ _ _ call
  exact ⟨d₀,k₀,S.n+S.s,hg,S.inputs,hs.reduce (g:=(1+c)*t) call⟩

theorem gate_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToGate C c δ) : Claim :=
  forward_conditional hC hc hc' hδ hδ' forward.toDT

end FourTerm
