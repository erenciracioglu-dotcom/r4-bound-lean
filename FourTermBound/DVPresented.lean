module

public import FourTermBound.DVPolarAverage
public import FourTermBound.DVFromImage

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
variable {γ σ : Type} [Fintype γ] [DecidableEq γ] [Countable σ]

/-- A model on the monomial coordinates. The sheets may be indexed
by arbitrary countable data. There is one common choice of the
designated pairs for all positions. -/
structure Presentation (A : Chart p w U) (γ σ : Type) [Fintype γ] [DecidableEq γ] where
  D : Products p A.a (DS.rest p A.a)
  G : Kinds A
  axes : DL.RealAxes U.W γ
  M : Matrix γ γ ℝ
  det : M.det ≠ 0
  loc : γ → Fin A.a
  X : σ → Mono A.total × γ → ℝ
  weight : σ → ℝ≥0∞

namespace Presentation
variable (J : Presentation A γ σ)

def input (Z : A.Coeff) :=
  Whole.total J.M (axesInput (A:=A) J.D J.loc) J.X J.weight (J.axes.coordsAt A.b Z)

def Represents (H : LiftLaw A) := ∀ Z, ENNReal.ofReal (H.density Z) = J.input Z

def imageRows (hj : j ≤ 3) (X : Table A.total j) (i : γ) :=
  (allRow (A:=A) J.D (J.loc i)).realLaw (A.pairedAt_inj J.D hj (J.loc i)) X

def output (hj : j ≤ 3) (X : Table A.total j) :=
  J.axes.meanAt A.b J.M X (J.imageRows hj X) J.X J.weight

variable {H : LiftLaw A}

include call in
lemma on_good (hJ : J.Represents H) (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (h : passes J.D hj b x) (hi : In (rows (combine x y)) A.box.sites) :
    DM.Cube.FiberMean (hom (rows (combine x y))) H.density (J.output hj (combine x y)) :=
  J.axes.fiberMean H.regular (real_average call σ J.det hb hE h hi J.loc) hJ

theorem fiber_data (hJ : J.Represents H) (call : Call p C δ w t I f U)
    (hb : B p ≤ b) (hE : b^100 ≤ E p) (hj : j ≤ 3) (hv : DI.Slice b A.box V) :
    H.FiberData J.D hj b V (J.output hj) := by
  intro X hx hh
  change X ∈ cubes (n:=A.longs+A.actual) j V at hx
  rw [join_all (n:=A.longs) (m:=A.actual) V j] at hx
  obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  exact J.on_good call hJ hb hE ((good_iff hj J.D b x y).mp hh) (actual_inside hv hx hy)

end Presentation
end LiftLaw
end DN
end FourTerm
