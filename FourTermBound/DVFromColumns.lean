module

public import FourTermBound.DVDisplacement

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

variable (hc : H.Columns)
include call hc

theorem supported : G.Supported := by
  intro s hs q hq z hz k
  exact H.displaced call hc hs hq (site_allowed hz) k

theorem at_coefficient {s : Tickets A β} {q : Mono A.total → γ → ℝ}
    (hs : J.weight s ≠ 0) (hq : ∀ i, axesInput (A:=A) J.D J.loc i (fun m => q m i) ≠ 0)
    (m : Mono A.total) (k : Fin d) :
    |G.code.displacement (q m) (G.words s m) k| ≤ chartWidth (B p) w / 10 := by
  have hr : readR (DM.unitAt m) q = q m := by
    funext i
    rw [readR_at]
    simp [DM.unitAt]
  have hz : readZ (DM.unitAt m) (G.words s) = G.words s m := by
    funext i
    rw [readZ_at]
    simp [DM.unitAt]
  rw [← hr,← hz]
  exact H.displaced call hc hs hq (single_allowed A m) k

theorem from_columns {Q : LiftLaw A} (hq : J.Represents Q)
    (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ) (ha : DualBounds A b) :
    Q.Comparison call b :=
  H.comparison call hq (H.supported call hc) hb hE hμ ha

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
