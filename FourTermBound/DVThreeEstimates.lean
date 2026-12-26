module

public import FourTermBound.DVDoublingInputs
public import FourTermBound.DVDATheorem

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

theorem DG.verified_progressions (hD : 10^600 ≤ (D:ℝ)) : DG.Progressions D :=
  (DA.Model.small_doubling hD).progressions

theorem DG.verified_sampling (hD : 10^600 ≤ (D:ℝ)) : DG.QuadraticSampling D :=
  (DG.verified_progressions hD).inverse.sampling

theorem DG.verified_exchange (hD : 10^600 ≤ (D:ℝ)) : DI.Sample.Exchange D := by
  have hs := (DD.factorization D).scalar (DG.verified_sampling hD)
  exact hs.listed.pair.common.principal.initial.exchange (DG.linear D)

/-- The sampled inverse and DH exchange are supplied. The remaining estimates
are the absolute fixed-dimensional inverse, scalar comparison and return contacts. -/
theorem three_estimates_conditional (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  contact_conditional h hc hc' hδ hd dc (DG.verified_exchange hD) df ds

end FourTerm
