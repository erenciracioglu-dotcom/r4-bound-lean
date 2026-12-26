module

public import FourTermBound.DVFactorSamples
public import FourTermBound.DVCommonBound

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

/-- Only the per-function DI score and a sample-only factorization
with a common finite set of middle readings are used here. -/
theorem individual_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Individual C c)
    (h : SampleFactors (C^8) δ) : Claim :=
  sample_factors_conditional (hC.trans (DI.constant_inc hC)) hc hc' hδ hd
    (di.uniform hC hc hc') h

end FourTerm
