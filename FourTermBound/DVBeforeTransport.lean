module

public import FourTermBound.DVCXApplied

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

def ToTransport (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeTransport M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToTransport.real (h : ToTransport C c δ) : ToReal C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hf,ht,hc,R,W,h,hK,hl,hs⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,W.reduce hK hl hs hc ht hf h⟩

theorem before_transport_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToTransport C c δ) : Claim :=
  before_real_conditional hC hc hc' hδ hδ' forward.real

end FourTerm
