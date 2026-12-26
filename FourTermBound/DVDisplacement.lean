module

public import FourTermBound.DVDecodeAt
public import FourTermBound.DVChartWidth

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

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}


variable {i : Fin A.a} {Y : ℝ}

open MeasureTheory
open scoped ENNReal
open DL DL.Code FiberSum.Split.Whole
variable {γ σ χ : Type} [Fintype γ] [DecidableEq γ] 
  {u : Inputs A} {L : A.Coeff}

variable {β : Type} [Fintype β]

namespace Presentation
variable {J : Presentation A γ (Tickets A β)}

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

open CoeffRow Cover

def sheetScale : Sheets A β → ℝ :=
  Sum.elim H.large.size (Sum.elim (fun _ => 0) (scale A))

/-- Only the non-omitted columns enter the displacement estimate.
An omitted coordinate vanishes exactly. -/
structure Columns : Prop where
  along : ∀ i k, |J.axes.embed (basisVector i) k| ≤ 2 * chartWidth (B p) w
  extra : ∀ i k, H.sheetScale i * |G.code.extra (basisVector i) k| ≤
    2 * chartWidth (B p) w

variable {s : Tickets A β} {q : Mono A.total → γ → ℝ}
  {v : Word A.total}

include H
lemma dimensions : Fintype.card γ + Fintype.card (Sheets A β) = d := by
  have he := Fintype.card_congr (Equiv.ofBijective _ H.equiv)
  simp only [Fintype.card_sum,Fintype.card_fin] at he
  simp only [Sheets,Axis,Fintype.card_sum,Fintype.card_fin]
  have := A.dims
  omega

include call

lemma sheet_bound (hs : J.weight s ≠ 0) (hu : Allowed A v) (i : Sheets A β) :
    |lift (readZ v (G.words s)) i| ≤ H.sheetScale i * axisCost p := by
  rw [lift,readZ_at,H.draws]
  rw [H.weights] at hs
  rcases i with i|o|a
  · exact H.large.big_cost call hs hu i
  · simp [Lottery.words,sheetScale]
  exact actual_cost hu a

omit [Fintype β] H in
lemma axis_bound (hq : ∀ i, axesInput (A:=A) J.D J.loc i (fun m => q m i) ≠ 0)
    (hu : Allowed A v) (i : γ) :
    |readR v q i| ≤ axisCost p := by
  rw [readR_at]
  exact real_sum call (J.loc i) (hq i) hu

theorem displaced (hc : H.Columns) (hs : J.weight s ≠ 0)
    (hq : ∀ i, axesInput (A:=A) J.D J.loc i (fun m => q m i) ≠ 0)
    (hu : Allowed A v) (k : Fin d) :
    |G.code.displacement (readR v q) (readZ v (G.words s)) k| ≤ chartWidth (B p) w / 10 := by
  have hr := columns_bound (w:=chartWidth (B p) w) J.axes.embed (fun _ => 1) (readR v q) (cost_nn p)
    (by simpa only [one_mul] using axis_bound (J:=J) call hq hu)
    (by simpa only [one_mul] using hc.along) k
  have hz := columns_bound G.code.extra H.sheetScale _ (cost_nn p)
    (H.sheet_bound call hs hu) hc.extra k
  rw [displacement,Pi.add_apply]
  apply (abs_add_le _ _).trans
  apply (add_le_add hr hz).trans
  rw [← add_mul,← add_mul,← Nat.cast_add,H.dimensions,← mul_assoc]
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  exact (mul_le_mul_of_nonneg_right (cost_small A.big call.capacity) hv.le).trans_eq (by ring)

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
