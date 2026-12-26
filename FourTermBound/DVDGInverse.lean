module

public import FourTermBound.DVDGTrain
public import FourTermBound.DVDGSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

theorem DG.Inverse.sampling {D : ℕ} (h : DG.Inverse D) : DG.QuadraticSampling D :=
  h.ambient.sampling

end FourTerm
