module

public import FourTermBound.DVTrackedLaw
public import FourTermBound.DVAtlas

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

namespace Atlas
variable (S : Atlas p w U) (y : Center U)


def dataAt (call : Call p C δ w t I f U) (y : Center U) :=
  S.data.localData call S.rows S.upper S.aligned y

lemma alignedAt : (S.dataAt call y).Aligned := S.aligned
lemma rowsAt : (S.dataAt call y).Rows :=
  S.data.local_rows call S.rows S.upper S.aligned y
lemma columnsAt : (S.dataAt call y).Columns :=
  S.data.local_columns call S.columns S.rows S.upper S.aligned y

def precise (call : Call p C δ w t I f U) (y : Center U) :=
  (S.dataAt call y).tracked call (S.columnsAt call y) (S.rowsAt call y) (S.alignedAt call y)

def actualDensities (call : Call p C δ w t I f U) : Densities p w U :=
  { S.densities call with lift := S.precise call }

def draw (call : Call p C δ w t I f U) (y : Center U) := (S.precise call y).law call

theorem actual_mean : ((S.actualDensities call).family call).Compares call :=
  (S.actualDensities call).compares call

theorem actual_mixed : (S.precise call y).Mixed call := S.mixed call y

theorem actual_rank :
    (S.draw call y).prob (fun R => ¬ R.Good) ≤ exp (-((p:ℝ)^2)) :=
  (S.precise call y).rank_bound call (S.actual_mixed call y)

theorem actual_comparison (hb : budget p w ≤ b) (hE : b^100 ≤ E p) :
    (S.precise call y).Comparison call b := by
  have h : 0 ≤ budget p w := le_trans
    (by linarith only [S.reference.big] : 0 ≤ B p) (budget_ge p w)
  exact (S.dataAt call y).tracked_comparison call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) ((budget_ge p w).trans hb) hE
    ((exp_monotone (neg_le_neg (pow_le_pow_left₀ h hb 6))).trans S.lower)

theorem faithful : ∀ R ∈ (S.draw call y).nodes, LiftLaw.Faithful call R :=
  fun _ hr => (S.dataAt call y).faithful call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) S.clear hr

def ActualReturn (call : Call p C δ w t I f U) : Prop :=
  ∀ᵐ y ∂(S.actualDensities call).ν, Returns (S.draw call y)

theorem sufficient (h : S.ActualReturn call) : ∀ᵐ y ∂(S.actualDensities call).ν,
    ((S.actualDensities call).lift y).Mixed call ∧
    Returns (((S.actualDensities call).lift y).law call) :=
  h.mono fun y hy => ⟨S.actual_mixed call y,hy⟩

end Atlas
end DN
end FourTerm
