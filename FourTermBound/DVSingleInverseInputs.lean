module

public import FourTermBound.DVQuadraticInputs
public import FourTermBound.DVDGInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The remaining sampling-independent inverse problem in DG is
one correlation against a single term. -/
theorem single_inverse_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dg : DG.Inverse D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  quadratic_sampling_conditional h hc hc' hδ hd dc dg.sampling df ds

end FourTerm
