module

public import FourTermBound.DVMass
public import FourTermBound.DVLinearInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

/-- The return estimate used for the first score discount. -/
theorem DK.mass (hC : 100 ≤ C) : Feasible C := (DK.ordinary hC).feasible hC

/-- Preparation for arbitrary input scores in the indicated range, including
the case of an empty list of quadratic coordinates. -/
theorem DK.preparation (hC : 100 ≤ C) : Preparation C := DK.prepare hC (DK.mass hC)

/-- The interval claim from the DJ comparison and the forward argument to DT. -/
theorem dk_conditional (hC : 100 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2)
    (dj : DJ.Comparison C) (forward : ToDT C c δ) : Claim :=
  dt_conditional hc hc' hδ hδ' (DK.preparation hC) dj forward

end FourTerm
