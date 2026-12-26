module

public import FourTermBound.DVScalarInputs
public import FourTermBound.DVDDChecks

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The fixed-test sampling and one scalar lattice estimate now
suffice for DH. The other three inputs are unchanged. -/
theorem dd_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dg : DG.QuadraticSampling D)
    (dd : DD.Factorization D) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  dh_scalar_conditional h hc hc' hδ hd dc (dd.scalar dg) df ds

end FourTerm
