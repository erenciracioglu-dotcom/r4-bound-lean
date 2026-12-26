module

public import FourTermBound.DVForecastCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

include call hg in
/-- DR (2) after spatial smoothing and modular truncation.
The original actual-axis indicators are retained. -/
theorem approximate (hz : b ≤ z) (he : z ≤ E p) (hm : exp (-(b^6)) ≤ A.μ) :
    (∀ x, |J.weight R h x| ≤ exp (b^14)) ∧
    ∃ S : J.Smooth R z,
      avg I.sites (fun i => |J.weight R h i - S.value h i|) ≤ exp (-(z^23)) := by
  obtain ⟨S⟩ := J.smooth_exists R call hg hz he
  exact ⟨fun x => J.cap R h call hg x hm,S,S.loss h call hg hm⟩

end Segment
end DN

end FourTerm
