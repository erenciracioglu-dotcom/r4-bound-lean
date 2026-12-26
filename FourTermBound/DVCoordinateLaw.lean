module

public import FourTermBound.DVInputMean
public import FourTermBound.DVCandidate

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

open Geometry
variable {s : Tickets A β} {h : Mono A.total × γ → ℤ}
  (hc : H.Columns)

omit [Fintype β] in
theorem input_cont (J : Presentation A γ (Tickets A β)) (i : γ) :
    Continuous (axesInput (A:=A) J.D J.loc i) :=
  (allRow (A:=A) J.D (J.loc i)).realInput_cont A.big

omit [Fintype β] in
theorem input_nn (J : Presentation A γ (Tickets A β)) (i : γ) (x : Mono A.total → ℝ) :
    0 ≤ axesInput (A:=A) J.D J.loc i x :=
  (allRow (A:=A) J.D (J.loc i)).realInput_nn A.big x

omit [Fintype β] in
theorem input_prob (J : Presentation A γ (Tickets A β)) (i : γ) :
    ∫ x, axesInput (A:=A) J.D J.loc i x = 1 :=
  (allRow (A:=A) J.D (J.loc i)).realInput_prob A.big

include call hc

theorem candidate_total : DM.ShiftMean H.candidate 1 := by
  have hw : ∑' s, J.weight s = 1 := by rw [H.weights,H.large.weight_total call]
  have hw' : (∑' s, J.weight s) ≠ ⊤ := by rw [hw]; simp
  have hh := J.axes.full_mean J.det (input_cont J) (input_nn J) (input_prob J) hw'
    (H.candidate_nn call) (X:=J.X) (c:=A.b) (H.represents call hc)
  rwa [hw,ENNReal.toReal_one] at hh

variable (hr : DM.Profile H.candidate 2 (P p^6))

def build : LiftLaw A where
  density := H.candidate
  regular := hr
  total := H.candidate_total call hc
  chart _ h := H.charted call hc (H.positive call hc h)
  localize _ h := H.localized call hc (H.positive call hc h)
  retain _ _ := J.D

theorem built_comparison (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ)
    (ha : DualBounds A b) :
    (H.build call hc hr).Comparison call b :=
  H.from_columns call hc (H.represents call hc) hb hE hμ ha

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
