module

public import FourTermBound.DVMatchingInputs
public import FourTermBound.DVLinearPartners

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- With the top degree and linear partners on the unconstrained paths. -/
theorem partner_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.PartnerInput D) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  matching_conditional h hc hc' hδ hd dc dh.matching df ds

end FourTerm
