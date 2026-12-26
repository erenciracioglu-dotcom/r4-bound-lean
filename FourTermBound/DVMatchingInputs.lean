module

public import FourTermBound.DVContactInputs
public import FourTermBound.DVDHExchange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- Fixed-dimensional inverse score, same-group matches on unconstrained
and constrained affine samples, and the unconstrained scalar transfer. -/
theorem matching_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.Matching D) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  contact_conditional h hc hc' hδ hd dc dh.exchange df ds

end FourTerm
