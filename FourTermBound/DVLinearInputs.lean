module

public import FourTermBound.DVPartnerInputs
public import FourTermBound.DVDGApplication

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- With the initial DH shape and DGsample for affine phases on the unconstrained paths. -/
theorem linear_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.Initial D) (dg : DG.Linear D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  partner_conditional h hc hc' hδ hd dc (dh.partners dg) df ds

end FourTerm
