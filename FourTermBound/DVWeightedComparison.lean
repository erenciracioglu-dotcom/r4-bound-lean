module

public import FourTermBound.DVThreeEstimates
public import FourTermBound.DVDFIntegration

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


variable {D : ℕ} {c δ : ℝ}

/-- Scalar comparison is now needed in weighted form only for the actual
sampling scales with a proved regular tree and site estimates on each cell. -/
theorem weighted_comparison_conditional (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (df : DF.Comparison D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  individual_conditional (DI.Sample.large_enough h.size) hc (by linarith only [hc']) hδ hd
    (DI.Sample.tree_individual h hc hc' dc (DG.verified_exchange hD) df) ds.factors

end FourTerm
