module

public import FourTermBound.DVLinearInputs
public import FourTermBound.DVLinearSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- DGsample for affine phases is now supplied. The first DH representation remains an input. -/
theorem initial_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.Initial D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  linear_conditional h hc hc' hδ hd dc dh (DG.linear D) df ds

end FourTerm
