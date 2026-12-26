module

public import FourTermBound.DVRanks
public import FourTermBound.DVReturnInduction

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

/-- The interval claim from the ordinary quadratic inverse estimate in DK,
the DJ comparison, and the prepared analysis up to DT. -/
theorem ordinary_conditional (hC : 100 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (ord : DK.Ordinary C)
    (dj : DJ.Comparison C) (forward : ToDT C c δ) : Claim :=
  feasible_conditional hC hc hc' hδ hδ' (ord.feasible hC) dj forward

end FourTerm
