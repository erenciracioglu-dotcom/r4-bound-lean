module

public import FourTermBound.DVLocalComparison
public import FourTermBound.DVDFArithmetic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

/-- The scalar comparison now requires only the finite residue inputs
on the actual integer sampler. The absolute inverse and contact estimates
remain separate hypotheses. -/
theorem residue_inputs_conditional (h : DI.Sample.Ready D c) (hD : 10^600 ≤ (D:ℝ))
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (hm : 96*((D:ℝ)^2)⁻¹ ≤ c)
    (dc : DI.Sample.Absolute D c) (df : DF.Residues.Arithmetic D)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  local_comparison_conditional h hD hc hc' hδ hd dc
    (df.local_input (lt_of_lt_of_le (by positivity) hD) hm (by linarith only [hc'])) ds

end FourTerm
