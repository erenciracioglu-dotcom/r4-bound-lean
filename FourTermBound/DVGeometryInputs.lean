module

public import FourTermBound.DVDDInputs
public import FourTermBound.DVDDPairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- In DD only the short lattice coordinates and sections
of §2 are required. In DG the quadratic estimate is open. -/
theorem geometry_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dg : DG.QuadraticSampling D)
    (dd : DD.Geometry D) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  dd_conditional h hc hc' hδ hd dc dg dd.factor df ds

end FourTerm
