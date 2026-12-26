module

public import FourTermBound.DVFromForecast
public import FourTermBound.DVSeen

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

def IntegralComparison (S : Atlas p w U) (call : Call p C δ w t I f U)
    (y : Center U) (b : ℝ) :=
  ∀ R ∈ (S.draw call y).nodes, R.Good →
    ∀ J : Segment ((S.actualDensities call).atlas y) b,
      (S.dataAt call y).ForecastSide (((S.actualDensities call).atlas y).real_size call) J R

/-- Only the site integral side of the scalar comparison is required.
The discrete path side uses all the measured coefficients of the draw. -/
theorem from_ideal (hb : budget p w ≤ b) (hE : b^40002 ≤ E p)
    (hm : exp (b^20000) ≤ (modulusLimit (budget p w):ℝ))
    (hs : S.IntegralComparison call y b) :
    ScalarBound (((S.actualDensities call).atlas y).real_size call) (S.draw call y) b := by
  have h₁ : 1 ≤ b := by linarith only [S.reference.big,budget_ge p w,hb]
  apply S.forecast_transfer call y hb ((pow_le_pow_right₀ h₁ (by decide : 20000 ≤ 40002)).trans hE)
  intro R hr hg J
  exact (S.dataAt call y).direct call (S.columnsAt call y) (S.rowsAt call y) (S.alignedAt call y)
    J R hE (S.observations call y R hr) _ hm (hs R hr hg J)

end Atlas
end DN

end FourTerm
