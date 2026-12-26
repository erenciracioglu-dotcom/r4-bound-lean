module

public import FourTermBound.DVIndividualEntry
public import FourTermBound.DVInverseInputs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The three inverse inputs on the 32-dimensional samples, plus
the sampled factors on the repaired constrained paths, suffice. -/
theorem sampling_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DI.Sample.Exchange D) (df : DI.Sample.Scalar D c)
    (ds : SampleFactors (DI.Sample.constant D ^ 8) δ) : Claim :=
  individual_conditional (DI.Sample.large_enough h.size) hc (by linarith only [hc']) hδ hd
    (DI.Sample.individual h hc hc' dc dh df) ds

end FourTerm
