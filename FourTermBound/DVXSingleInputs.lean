module

public import FourTermBound.DVAfterCZ
public import FourTermBound.DVDBSingle

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {A H ε : ℝ}

/-- DV with the linear cut input proved and the simultaneous comparison
reduced to a fixed family that resolves each significant frequency.
The two remaining estimates are that single-frequency family and the
return contacts. -/
theorem single_conditional (h : CZ.Financed D A H ε)
    (hs : DB.SingleInput D A H ε)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) (ε/32)) : Claim :=
  after_cz_conditional h
    (hs.pairs (by linarith only [h.paid.scale]) h.paid.cost
      (le_trans (by decide) h.paid.basic) h.paid.fee h.paid.pos h.paid.small) ds

end FourTerm
