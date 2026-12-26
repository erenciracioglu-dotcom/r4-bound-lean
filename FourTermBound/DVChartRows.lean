module

public import FourTermBound.DVDiscreteLaw
public import FourTermBound.DVPhysicalImage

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

/-- Data required to identify all the axes of the physical chart.
The determinant identity is the volume normalization in DL. -/
structure CoordinateData {J : Presentation A γ (Tickets A β)} (G : J.Geometry (Sheets A β)) where
  large : Lottery A β
  equiv : Function.Bijective (Sum.elim J.loc large.loc)
  continuous : ∀ i, J.G.kind (J.loc i) = none
  discrete : ∀ i, J.G.kind (large.loc i) = some (large.size i)
  weights : J.weight = large.weight J.D
  draws : G.words = Lottery.words A
  sheets : G.code.sheet = large.rowsFor
  volume : |J.M.det| = A.μ⁻¹ * ((∏ i, large.size i) * Lottery.discreteScale A)

namespace CoordinateData
variable {G : J.Geometry (Sheets A β)} (H : CoordinateData G)

include H

lemma match_event (X : Table A.total j) (Z : Table I.n j) :
    G.code.event X G.words (targets A Z) = H.large.checks X Z := by
  funext s
  apply propext
  rw [Code.event,Lottery.checks]
  constructor
  · intro he a
    funext k
    have hm := congrFun (congrFun he k) a
    rw [sendZ_at,G.digit_col,H.draws,H.sheets] at hm
    exact hm
  intro he
  funext k a
  rw [sendZ_at,G.digit_col,H.draws,H.sheets]
  exact congrFun (he a) k

include call in
lemma discrete_mass (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :
    ((∏ i, H.large.size i) * Lottery.discreteScale A) ^ Fintype.card (Pos j) *
      G.probability (combine x y) Z =
      (∏ i, largeMass (H.large.loc i) J.D (H.large.size i) x y
        (integerWord A (A.deck (H.large.loc i)) Z)) *
        ((∏ o, omittedMass A Z o) * ‖outputAtoms A (observed A Z) y‖) := by
  apply H.large.rescale x y Z J.D
  rw [Geometry.probability,H.weights,H.match_event]
  exact H.large.check_mass call x y Z J.D

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
