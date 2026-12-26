module

public import FourTermBound.DVWeightedComparison
public import FourTermBound.DVDFLocalInput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The scalar input is localized to a finite Fourier sum on each physical cell. -/
theorem local_comparison_conditional (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (df : DF.LocalInput D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  weighted_comparison_conditional h hD hc hc' hδ hd dc
    (df.comparison hc (by linarith only [hc'])) ds

end FourTerm
