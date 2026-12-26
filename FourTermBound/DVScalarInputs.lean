module

public import FourTermBound.DVPairInputs
public import FourTermBound.DVScalarPartnerDirect

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- Each active frequency may choose its own partner from the same
list, and its own horizontal space and splitting on each path. -/
theorem dh_scalar_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.ScalarInput D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  dh_pairs_conditional h hc hc' hδ hd dc dh.listed.pair df ds

end FourTerm
