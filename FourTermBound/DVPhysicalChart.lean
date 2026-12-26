module

public import FourTermBound.DVPhysicalValues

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

namespace Presentation
variable {J : Presentation A γ σ}

structure Geometry (J : Presentation A γ σ) (χ : Type) where
  code : DL.Code J.axes J.M χ
  words : σ → Mono A.total → χ → ℤ
  position : J.X = code.offset words
  deck : ∀ i, code.deck i = A.deck (J.loc i)
  coordinate : ∀ (x : Vec d) i, J.axes.coords x i =
    mat A.row (fun k => x k/chartWidth (B p) w) (J.loc i)

namespace Geometry
variable (G : J.Geometry χ)

def Supported : Prop :=
  ∀ s, J.weight s ≠ 0 → ∀ x : Mono A.total → γ → ℝ,
    (∀ i, axesInput (A:=A) J.D J.loc i (fun m => x m i) ≠ 0) →
    ∀ z ∈ A.box.sites, ∀ k,
      |G.code.displacement (readR (atMono (A.homogeneous z)) x)
        (readZ (atMono (A.homogeneous z)) (G.words s)) k| ≤ chartWidth (B p) w/10

lemma safe (hs : G.Supported) (hi : In (rows X) A.box.sites) :
    G.code.Safe X G.words J.weight (axesInput (A:=A) J.D J.loc) (chartWidth (B p) w/10) := by
  intro s hw x hx r
  rw [whenAt,A.cube_hom]
  exact hs s hw x hx _ (hi r)

def realTarget (J : Presentation A γ σ) (Z : Table I.n j) (p : Pos j × γ) :=
  outputWord A (J.loc p.2) Z p.1

lemma deck_col (Z : Table I.n j) (i : γ) :
    FiberSum.Cover.Block.take (G.code.deckTarget (targets A Z)) i =
      -integerWord A (A.deck (J.loc i)) Z := by
  funext k
  simp only [FiberSum.Cover.Block.take,deckTarget,readZ_at,label,G.deck,targets,
    integerWord,Series.extract,readHeight,readRow,Pi.neg_apply,mul_neg,sum_neg_distrib]

lemma digit_col (Z : Table I.n j) (o : χ) (k : Pos j) :
    readZ (Series.sign k) (fun r => G.code.digit (targets A Z r)) o =
      integerWord A (G.code.sheet o) Z k :=
  readZ_at _ _ _

include call G in
lemma target (X : Table A.total j) (u : Inputs A) :
    wanted J.axes X (centeredAt A (A.coefficients call u)) (targets A (siteTable X u)) =
      realTarget J (siteTable X u) := by
  funext p
  rw [wanted,realTarget,readR_at,outputWord,realWord]
  refine sum_congr rfl fun s _ => ?_
  rw [G.coordinate]
  simp only [Pi.sub_apply,physical,targets,height,FiberSum.Cover.lift]
  rfl

end Geometry
end Presentation
end LiftLaw
end DN
end FourTerm
