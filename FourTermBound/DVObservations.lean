module

public import FourTermBound.DVPathDeck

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


variable {R : Drawn A} {z : Pt A.total}

/-- The observable data in DR (2) at an individual parameter.
No goodness or slice hypothesis is needed for these identities. -/
structure TracksAt (R : Drawn A) (z : Pt A.total) : Prop where
  space : ∀ i, |normalized I (R.R.site z) i -
    R.R.frame.atReal (Spatial.label A z ∘ A.first) (Spatial.label A z ∘ A.extra) i| ≤ sigma p/25
  near : ∀ k, |error A (R.R.site z) k| ≤ chartWidth (B p) w/10
  lift : ∀ i, |mat A.row (normalizedError A (R.R.site z)) i - R.D.out (theta A z) i| ≤
    4*B p^2*sigma p
  deck : ∀ i, (R.P i).eval (z ∘ A.number) = readHeight A (A.deck i) (R.R.site z)
  omitZero : ∀ i, readHeight A (A.O i) (R.R.site z) = 0
  left : ∀ i, sheetAt A (.inl i) (R.R.site z) = A.large.R.products (z ∘ firstAt A) i
  right : ∀ i, sheetAt A (.inr i) (R.R.site z) = A.small.R.products (z ∘ lastAt A) i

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

include call hc hd ha
variable {R : Drawn A} (hr : R ∈ ((H.tracked call hc hd ha).law call).nodes)
  {z : Pt A.total} (hz : z ∈ A.box.sites)
include hr hz


theorem observations (hD : J.D.Clear) : TracksAt R z where
  space i := by
    rw [normalized,R.R.split,add_sub_cancel_left]
    exact R.R.small hz i
  near k := (H.path_poly call hc hd ha hr hz k).2.2
  lift := H.path_output call hc hd ha hr hz hD
  deck := H.path_deck call hc hd ha hr hz hD
  omitZero := H.path_omitted call hc hd ha hr hz
  left := H.path_left call hc hd ha hr hz
  right := H.path_right call hc hd ha hr hz

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
