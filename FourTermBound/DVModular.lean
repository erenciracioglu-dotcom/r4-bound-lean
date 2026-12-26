module

public import FourTermBound.DVModApplied
public import FourTermBound.DVModEmpty

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


/-- Forecast with the real replacements of DT and the original modular
sampling of DR. The group and orbit coordinates are those of DVModInput. -/
def ToMod (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d),
    Call p C δ w t I f U →
    ∃ (m k : ℕ) (S : DT.Setup p w U m k) (O : DT.Outputs S) (M : DT.Modular O),
      GroupSize C t m k ∧ DT.BeforeMod M (fun i => f i-(1+c)*t)

variable {C : ℕ} {c δ : ℝ}

theorem ToMod.adjusted (h : ToMod C c δ) (dq : DQ.Representation C) : ToAdjusted C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,hs⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,hg,hs.reduce call.forecast.large call.capacity (M.truncated call hg dq)⟩

theorem modular_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (dq : DQ.Representation C) (forward : ToMod C c δ) : Claim :=
  adjusted_conditional hC hc hc' hδ hδ' (forward.adjusted dq)

end FourTerm
