module

public import FourTermBound.DVDDPairs
public import FourTermBound.DVDDPacking

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

/-- DD for the integral alternating laws and the quantitative parameters used in DH. -/
theorem DD.factorization (D : ℕ) : DD.Factorization D := (DD.geometry D).factor

end FourTerm
