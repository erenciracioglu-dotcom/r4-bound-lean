module

public import FourTermBound.DVSlowContrast

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

def ToRegular (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeRegular M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToRegular.transport (h : ToRegular C c δ) : ToTransport C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hb⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,hb.apply call.forecast.large call.capacity⟩

theorem before_regular_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToRegular C c δ) : Claim :=
  before_transport_conditional hC hc hc' hδ hδ' forward.transport

end FourTerm
