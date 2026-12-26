module

public import FourTermBound.DVResidueInputs
public import FourTermBound.DVDFBasisChange

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

theorem DF.verified_comparison (hD : 10^600 ≤ (D:ℝ)) (hc : 0 < c) (hc' : c ≤ 1/16)
    (hm : 96*((D:ℝ)^2)⁻¹ ≤ c) : DF.Comparison D c := by
  have hu : c ≤ 1 := by linarith only [hc']
  exact ((DF.Residues.verified_arithmetic D).local_input
    (lt_of_lt_of_le (by positivity) hD) hm hu).comparison hc hu

theorem DI.verified_individual (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hm : 96*((D:ℝ)^2)⁻¹ ≤ c)
    (dc : DI.Sample.Absolute D c) : DI.Individual (DI.Sample.constant D) c :=
  DI.Sample.tree_individual h hc hc' dc (DG.verified_exchange hD)
    (DF.verified_comparison hD hc hc' hm)

theorem DI.verified_uniform (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hm : 96*((D:ℝ)^2)⁻¹ ≤ c)
    (dc : DI.Sample.Absolute D c) : DI.Uniform (DI.Sample.constant D ^ 8) c :=
  (DI.verified_individual h hD hc hc' hm dc).uniform (DI.Sample.large_enough h.size)
    hc (by linarith only [hc'])

/-- The four-term conclusion with two remaining estimates. The first
is an absolute fixed-dimensional inverse. The second concerns the
constrained samples with the revised spatial pivot law. -/
theorem two_inputs_conditional (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (hm : 96*((D:ℝ)^2)⁻¹ ≤ c)
    (dc : DI.Sample.Absolute D c) (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) :
    Claim :=
  residue_inputs_conditional h hD hc hc' hδ hd hm dc (DF.Residues.verified_arithmetic D) ds

end FourTerm
