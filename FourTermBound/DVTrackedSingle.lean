module

public import FourTermBound.DVSiteDensity
public import FourTermBound.DVTrackedAtlas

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

variable {L' : A.Coeff}

variable (hd : H.Rows)

variable (hu : A.AllUpper) (ha : H.Aligned) (y : Center U)

include call hc hd ha in
theorem tracked_single (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ) :
    (H.tracked call hc hd ha).Single call b := by
  have ht := J.image call (H.tracked_formula call hc hd ha) hb hE hμ
    (H.decodes call (H.supported call hc) hb hE)
  exact Projected.single call _ hb hE (H.dual_bounds hd hb)
    (ImageLaw.projected call ht hb hE)

end CoordinateData
end Presentation
end LiftLaw

namespace Atlas
variable (call : Call p C δ w t I f U)
variable (S : Atlas p w U) (y : Center U)

theorem actual_single (hb : budget p w ≤ b) (hE : b^100 ≤ E p) :
    (S.precise call y).Single call b := by
  have h : 0 ≤ budget p w := le_trans
    (by linarith only [S.reference.big] : 0 ≤ B p) (budget_ge p w)
  exact (S.dataAt call y).tracked_single call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) ((budget_ge p w).trans hb) hE
    ((exp_monotone (neg_le_neg (pow_le_pow_left₀ h hb 6))).trans S.lower)

end Atlas
end DN
end FourTerm
