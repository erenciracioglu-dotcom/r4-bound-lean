module

public import FourTermBound.DVSingleInverseInputs
public import FourTermBound.DVProgInverse

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- Conditional DV with the global inverse estimate stated for a single
ordinary progression phase on the product of padded cyclic groups. -/
theorem progressions_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dg : DG.Progressions D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  single_inverse_conditional h hc hc' hδ hd dc dg.inverse df ds

end FourTerm
