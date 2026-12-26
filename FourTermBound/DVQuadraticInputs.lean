module

public import FourTermBound.DVGeometryInputs
public import FourTermBound.DVDDFactorization

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- DD and the DH return from quadratic sampling have been proved.
The two inverse theorem inputs, scalar transport and contacts remain explicit. -/
theorem quadratic_sampling_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dg : DG.QuadraticSampling D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  dd_conditional h hc hc' hδ hd dc dg (DD.factorization D) df ds

end FourTerm
