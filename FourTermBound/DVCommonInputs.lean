module

public import FourTermBound.DVPrincipalInputs
public import FourTermBound.DVFixedDivision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The DH input consists of the simultaneous splitting before
the ambient partner division is fixed. -/
theorem common_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.CommonInput D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  principal_conditional h hc hc' hδ hd dc dh.principal df ds
end FourTerm
