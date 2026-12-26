module

public import FourTermBound.DVChartRows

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

open Kinds Geometry
variable (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j)

omit [Fintype β] in
lemma hit_deck :
    Hit (quadratics (combine x y)) (G.code.deckTarget (targets A Z)) ↔
      ∀ i, integerWord A (A.deck (J.loc i)) Z ∈ (square (rows (combine x y))).range := by
  simp only [Hit,G.deck_col,subgroup,quad_range,AddSubgroup.neg_mem_iff]

include H

lemma fees :
    (∏ i, J.G.fee x y Z (J.loc i)) =
      if Hit (quadratics (combine x y)) (G.code.deckTarget (targets A Z)) then
        ((square (rows (combine x y))).range.index:ℝ)^Fintype.card γ else 0 := by
  simp only [fee,latticeAt,H.continuous,Kinds.charge]
  rw [product_test (fun i => integerWord A (A.deck (J.loc i)) Z ∈
      (square (rows (combine x y))).range)
    (fun _ => ((square (rows (combine x y))).range.index:ℝ)),prod_const,card_univ]
  simp only [hit_deck]

lemma partition (F : Fin A.a → ℝ) :
    ∏ i, F i = (∏ i, F (J.loc i)) * (∏ i, F (H.large.loc i)) := by
  have he := (Equiv.ofBijective _ H.equiv).prod_comp F
  rw [← he,Fintype.prod_sum_type]
  rfl

lemma partitions (hj : j ≤ 3) :
    (∏ i, J.G.exactMass J.D hj x y Z i) =
      (∏ i, J.G.fee x y Z (J.loc i)) *
        (∏ i, J.imageRows hj (combine x y) i (Cover.Block.take (realTarget J Z) i)) *
        (∏ i, largeMass (H.large.loc i) J.D (H.large.size i) x y
          (integerWord A (A.deck (H.large.loc i)) Z)) := by
  rw [H.partition (J.G.exactMass J.D hj x y Z)]
  simp only [exactMass,H.continuous,H.discrete,prod_mul_distrib]
  rfl

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
