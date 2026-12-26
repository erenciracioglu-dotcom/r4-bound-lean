module

public import FourTermBound.DVPhysicalChart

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

namespace Geometry
variable (G : J.Geometry χ)

def probability (X : Table A.total j) (Z : Table I.n j) :=
  (Whole.weighted J.weight (G.code.event X G.words (targets A Z))).toReal

def normalized (hj : j ≤ 3) (X : Table A.total j) (Z : Table I.n j) :=
  ((square (rows X)).range.index:ℝ)^Fintype.card γ *
    (G.probability X Z * (if Hit (quadratics X) (G.code.deckTarget (targets A Z)) then
      cutoff A Z * Whole.mass J.M (J.imageRows hj X) (realTarget J Z) else 0))

include call in
theorem exact_output (hs : G.Supported) (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (h : passes J.D hj b x) (hi : In (rows (combine x y)) A.box.sites) (u : Inputs A) :
    J.output hj (combine x y) (A.coefficients call u) =
      G.normalized hj (combine x y) (siteTable (combine x y) u) := by
  let X := combine x y
  have hw : chartWidth (B p) w/10 < 1/2 := by
    linarith only [(chart_bounds A.big call.width).2,call.narrow]
  have hg (i) : ∃ e, (left e (quadratics X)).det ≠ 0 ∧
      picked e (quadratics X) (axesInput (A:=A) J.D J.loc i) = J.imageRows hj X i := by
    have hr := all_valid call (J.loc i) hb hE h hi
    exact ⟨slot hr.inj,nonsingular (hr.minor one_pos),hr.original⟩
  have hn (i z) : 0 ≤ J.imageRows hj X i z :=
    (all_valid call (J.loc i) hb hE h hi).real_nonneg X z
  have he := G.code.matched (fits_prior call u X) hw (G.safe hs hi) hg (physical_cut call u X)
  have ht := he.collapse_real hn (cutoff_nn _ _)
  rw [G.target call,subgroup,quad_range] at ht
  rw [output,DL.RealAxes.meanAt,G.position]
  exact ht

end Geometry
end Presentation
end LiftLaw
end DN
end FourTerm
