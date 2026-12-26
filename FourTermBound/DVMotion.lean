module

public import FourTermBound.DVModular
public import FourTermBound.DVSectionIdentity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {C : ℕ} {c δ : ℝ}

theorem motion_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (dq : DQ.Motion C) (forward : ToMod C c δ) : Claim :=
  modular_conditional hC hc hc' hδ hδ' dq.representation forward

end FourTerm
