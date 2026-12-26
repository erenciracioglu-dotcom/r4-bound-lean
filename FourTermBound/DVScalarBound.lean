module

public import FourTermBound.DVSampledIdeal
public import FourTermBound.DVCompleteForecast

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

open LiftLaw LiftLaw.ScalarWeight Segment
namespace Atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)


theorem integrals (hb : budget p w ≤ b) (he : b^60000 ≤ E p) :
    S.IntegralComparison call y b := by
  have h : 0 ≤ budget p w :=
    (by linarith only [S.reference.big] : 0 ≤ B p).trans (budget_ge p w)
  intro R _ hg J
  exact (S.dataAt call y).forecast_side call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) J R _ he hg
      ((exp_monotone (neg_le_neg (pow_le_pow_left₀ h hb 6))).trans S.lower)

/-- The scalar forecast error holds simultaneously on every slice at this
budget, in the actual retained-coefficient sampler, at any fixed center. -/
theorem scalar_bound (hb : budget p w ≤ b) (he : b^60000 ≤ E p)
    (hm : exp (b^20000) ≤ (modulusLimit (budget p w):ℝ)) :
    ScalarBound (((S.actualDensities call).atlas y).real_size call) (S.draw call y) b := by
  have h₁ : 1 ≤ b := by linarith only [S.reference.big,budget_ge p w,hb]
  exact S.from_ideal call y hb ((pow_le_pow_right₀ h₁ (by decide : 40002 ≤ 60000)).trans he)
    hm (S.integrals call y hb he)

end Atlas
end DN

end FourTerm
