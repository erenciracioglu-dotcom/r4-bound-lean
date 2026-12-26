module

public import FourTermBound.DVZeroAt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

theorem zeros_conditional {C : ℕ} {c δ : ℝ}
    (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (zeros : CY.CommonZeros)
    (forward : ToMod C c δ) : Claim :=
  pair_conditional hC hc hc' hδ hδ' zeros.pairs forward

end FourTerm
