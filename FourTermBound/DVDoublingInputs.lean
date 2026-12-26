module

public import FourTermBound.DVProgressionInputs
public import FourTermBound.DVDAInside

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {c δ : ℝ}

theorem DG.Model.SmallDoubling.progressions (h : DG.Model.SmallDoubling D) :
    DG.Progressions D := by
  intro I b hb hd hn hi _ W hw hc
  exact h.found hb hd hn hi hw hc.le

/-- The four open estimates include the arithmetic progression extraction
in the integer group. Its input and conclusion do not involve any phases. -/
theorem small_doubling_conditional (h : DI.Sample.Ready D c)
    (hc : 0 < c) (hc' : c ≤ 1/16) (hδ : 0 < δ) (hd : δ ≤ c/4)
    (dc : DI.Sample.Absolute D c) (da : DG.Model.SmallDoubling D)
    (df : DI.Sample.Scalar D c)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) δ) : Claim :=
  progressions_conditional h hc hc' hδ hd dc da.progressions df ds

end FourTerm
