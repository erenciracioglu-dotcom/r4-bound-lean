module

public import FourTermBound.DVForecastTests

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

theorem actual_approx (hb : budget p w ≤ b) (hE : b^3 ≤ E p)
    (J : Segment ((S.actualDensities call).atlas y) b) (R : Drawn ((S.actualDensities call).atlas y)) (hg : R.Good) :
    Approx ((S.actualDensities call).atlas y) b (J.scalar (((S.actualDensities call).atlas y).real_size call) R) := by
  have hl := (budget_ge p w).trans hb
  have h : 0 ≤ budget p w := le_trans
    (by linarith only [S.reference.big] : 0 ≤ B p) (budget_ge p w)
  have h₁ : 1 ≤ b := by linarith only [hl,S.reference.big]
  exact J.scalar_approx (((S.actualDensities call).atlas y).real_size call) call R hg hE
    ((exp_monotone (neg_le_neg (pow_le_pow_left₀ h hb 6))).trans S.lower)
    ((S.dataAt call y).dual_bounds (S.rowsAt call y) (hl.trans (le_self_pow₀ h₁ (by decide))))

theorem forecast_transfer (hb : budget p w ≤ b) (hE : b^20000 ≤ E p)
    (ht : OnTwists (((S.actualDensities call).atlas y).real_size call) (S.draw call y) b) : ScalarBound (((S.actualDensities call).atlas y).real_size call) (S.draw call y) b := by
  intro g hg
  obtain ⟨u,hu,hr⟩ := S.weight_comparison call y hb hE g hg
  refine ⟨u,hu,fun R hR => ⟨(hr R hR).1, fun hG J => ?_⟩⟩
  have h₁ : 1 ≤ b := by linarith only [S.reference.big,budget_ge p w,hb]
  exact (hr R hR).2 J.V J.fits _ (S.actual_approx call y hb
    ((pow_le_pow_right₀ h₁ (by decide : 3 ≤ 20000)).trans hE) J R hG) (ht R hR hG J)

end Atlas
end DN

end FourTerm
