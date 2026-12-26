module

public import FourTermBound.DVKeepProducts
public import FourTermBound.DVRankSampler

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


/-- The same positive-input law with the realized product data read
from the individual coefficients of the draw. -/
def tracked (call : Call p C δ w t I f U) (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned) :
    LiftLaw A :=
  { H.sampler call hc hd with
    retain _ hl := keep J.D (H.fits call hc hd ha (H.positive call hc hl)) }

include call hc hd ha

theorem tracked_formula : J.Represents (H.tracked call hc hd ha) :=
  H.sampler_formula call hc hd

theorem tracked_comparison (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ) :
    (H.tracked call hc hd ha).Comparison call b :=
  H.from_columns call hc (H.tracked_formula call hc hd ha) hb hE hμ (H.dual_bounds hd hb)

variable (hD : J.D.Clear)
include hD

theorem tracked_mixed : (H.tracked call hc hd ha).Mixed call :=
  H.sampler_mixed call hc hd hD

theorem tracked_rank :
    ((H.tracked call hc hd ha).law call).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  (H.tracked call hc hd ha).rank_bound call (H.tracked_mixed call hc hd ha hD)

omit hD in
theorem drawn_live {R : Drawn A} (hr : R ∈ ((H.tracked call hc hd ha).law call).nodes) :
    J.input (A.coefficients call R.R.inputs) ≠ 0 := by
  have hx := ((H.tracked call hc hd ha).decode call).corresponds hr
  exact H.positive call hc hx.2

theorem faithful {R : Drawn A} (hr : R ∈ ((H.tracked call hc hd ha).law call).nodes) :
    Faithful call R := by
  obtain ⟨u,rfl⟩ := ((H.tracked call hc hd ha).decode call).realized hr
  have ht := H.fits call hc hd ha (H.positive call hc (L:=A.coefficients call u.val) u.property.2)
  exact ⟨rfl,keep_clear J.D ht hD,keep_fits J.D ht,keep_tracks J.D ht⟩

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
