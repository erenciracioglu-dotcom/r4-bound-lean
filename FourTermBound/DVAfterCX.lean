module

public import FourTermBound.DVCXTranslation
public import FourTermBound.DVWeighted

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

theorem listed_after_cx (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToListed C c δ) : Claim :=
  weighted_conditional hC hc hc' hδ hδ' CX.weights forward

end FourTerm
