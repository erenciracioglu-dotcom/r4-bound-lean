module

public import FourTermBound.DVInitialInputs
public import FourTermBound.DVFromPrincipal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- For DH the remaining hypothesis is through the homogeneous
comparison. All lower terms, affine sampling and freezing are supplied. -/
theorem principal_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.PrincipalInput D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  initial_conditional h hc hc' hδ hd dc dh.initial df ds
end FourTerm
