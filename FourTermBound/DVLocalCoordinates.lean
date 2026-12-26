module

public import FourTermBound.DVChangeRows
public import FourTermBound.DVAveragedCenter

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

def localChart (call : Call p C δ w t I f U) (hd : H.Rows) (hu : A.AllUpper) (y : Center U) :=
  A.atCenter call (H.change_ok hd hu) y

def localLaw (call : Call p C δ w t I f U) (hd : H.Rows) (hu : A.AllUpper)
    (ha : H.Aligned) (y : Center U) :
    Presentation (H.localChart call hd hu y) γ (Tickets (H.localChart call hd hu y) β) where
  D := J.D
  G := H.kindsAt call hd hu ha y
  axes := J.axes
  M := J.M
  det := J.det
  loc := J.loc
  X := J.X
  weight := J.weight

def localCoordinates (call : Call p C δ w t I f U) (hd : H.Rows) (hu : A.AllUpper)
    (ha : H.Aligned) (y : Center U) :
    (H.localLaw call hd hu ha y).Geometry (Sheets (H.localChart call hd hu y) β) where
  code := G.code
  words := G.words
  position := G.position
  deck := G.deck
  coordinate := G.coordinate

def localData (call : Call p C δ w t I f U) (hd : H.Rows) (hu : A.AllUpper)
    (ha : H.Aligned) (y : Center U) :
    CoordinateData (H.localCoordinates call hd hu ha y) where
  large := ⟨H.large.loc,H.large.size,H.large.lower⟩
  equiv := H.equiv
  continuous := H.continuous
  discrete := H.discrete
  weights := H.weights
  draws := H.draws
  sheets := H.sheets
  volume := H.volume

include hc in
lemma local_columns : (H.localData call hd hu ha y).Columns := ⟨hc.along,hc.extra⟩

lemma local_rows : (H.localData call hd hu ha y).Rows := ⟨hd.zero,hd.size⟩

theorem local_input (L : A.Coeff) :
    (H.localLaw call hd hu ha y).input L = J.input (L+J.axes.change A.total A.b y) := by
  unfold Presentation.input
  rw [RealAxes.change,RealAxes.change_center]
  rfl

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
