module

public import FourTermBound.DVCXWeighted
public import FourTermBound.DVListed

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

theorem weighted_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (cx : CX.Weighted) (forward : ToListed C c δ) : Claim :=
  listed_conditional hC hc hc' hδ hδ' cx.translation forward

end FourTerm
