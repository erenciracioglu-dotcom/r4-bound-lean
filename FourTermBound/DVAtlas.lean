module

public import FourTermBound.DVCenterDensities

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

variable (call : Call p C δ w t I f U)

open MeasureTheory

/-- Geometric data on the prepared tuple. The reference chart
is specified at just one center. The integer words, weights and
normalizing factor are fixed by the coordinate identities. -/
structure Atlas (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) where
  reference : Chart p w U
  r : ℕ
  k : ℕ
  law : LiftLaw.Presentation reference (Fin r) (LiftLaw.Tickets reference (Fin k))
  geom : law.Geometry (LiftLaw.Sheets reference (Fin k))
  data : LiftLaw.Presentation.CoordinateData geom
  columns : data.Columns
  rows : data.Rows
  aligned : data.Aligned
  clear : law.D.Clear
  upper : reference.AllUpper
  lower : exp (-(budget p w^6)) ≤ reference.μ

namespace Atlas
variable (S : Atlas p w U) (y : Center U)

def densities (call : Call p C δ w t I f U) : Densities p w U :=
  S.data.densities call S.columns S.rows S.upper S.aligned

def tilt (call : Call p C δ w t I f U) (y : Center U) :=
  ((S.densities call).lift y).law call

def Return (call : Call p C δ w t I f U) : Prop :=
  ∀ᵐ y ∂(S.densities call).ν, Returns (S.tilt call y)

theorem mixed : ((S.densities call).lift y).Mixed call :=
  S.data.local_mixed call S.columns S.rows S.upper S.aligned y S.clear

theorem rank_failure :
    (S.tilt call y).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  ((S.densities call).lift y).rank_bound call (S.mixed call y)

theorem comparison (hb : budget p w ≤ b) (hE : b^100 ≤ E p) :
    ((S.densities call).lift y).Comparison call b := by
  have h : 0 ≤ budget p w := le_trans
    (by linarith only [S.reference.big] : 0 ≤ B p) (budget_ge p w)
  exact S.data.local_comparison call S.columns S.rows S.upper S.aligned y
    ((budget_ge p w).trans hb) hE ((exp_monotone
      (neg_le_neg (pow_le_pow_left₀ h hb 6))).trans S.lower)

theorem center_comparison : ((S.densities call).family call).Compares call :=
  (S.densities call).compares call

theorem enough (h : S.Return call) : ∀ᵐ y ∂(S.densities call).ν,
    ((S.densities call).lift y).Mixed call ∧ Returns (((S.densities call).lift y).law call) :=
  h.mono fun y hy => ⟨S.mixed call y,hy⟩

end Atlas
end DN
end FourTerm
