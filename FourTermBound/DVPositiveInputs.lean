module

public import FourTermBound.DVTwoInputs
public import FourTermBound.DVDCFunding

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {A H ε : ℝ}

theorem DC.Paid.uniform (h : DC.Paid D A H ε) (hz : DC.LinearInput D A H ε)
    (hb : DC.PairInput D A H ε) : DI.Uniform (DI.Sample.constant D ^ 8) (ε/8) :=
  DI.verified_uniform h.ready h.large (by linarith only [h.pos])
    (by linarith only [h.small]) h.funds_square (DC.absolute h.funds hz hb)

/-- The four-term assertion using the linear cut comparison, the
simultaneous quadratic comparison and the return contacts. All
dimensions and numeric bounds on D are in the explicit Paid record. -/
theorem positive_conditional (h : DC.Paid D A H ε)
    (hz : DC.LinearInput D A H ε) (hb : DC.PairInput D A H ε)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) (ε/32)) : Claim :=
  two_inputs_conditional h.ready h.large (by linarith only [h.pos])
    (by linarith only [h.small]) (by linarith only [h.pos]) (by linarith only)
    h.funds_square (DC.absolute h.funds hz hb) ds

end FourTerm
