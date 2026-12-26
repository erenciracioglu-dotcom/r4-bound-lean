module

public import FourTermBound.DVIsotropic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

/-- From the forward bound just before the modular replacement of DT §4.
The prime-power, finite-ring and truncation arguments are all discharged. -/
theorem before_mod_conditional {C : ℕ} {c δ : ℝ}
    (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToMod C c δ) : Claim :=
  modular_conditional hC hc hc' hδ hδ' (DQ.representation C) forward

end FourTerm
