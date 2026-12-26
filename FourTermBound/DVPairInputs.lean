module

public import FourTermBound.DVCommonInputs
public import FourTermBound.DVPairSanity

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The DH input is the list of fixed partners and separate
factorizations at the end of DH section 2. -/
theorem dh_pairs_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (dh : DH.PairInput D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  common_conditional h hc hc' hδ hd dc dh.common df ds

end FourTerm
