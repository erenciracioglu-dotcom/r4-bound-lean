module

public import FourTermBound.DVPresented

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

namespace Presentation
variable (J : Presentation A γ σ)

def Decodes (call : Call p C δ w t I f U) (b : ℝ) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ 3) (x : LongTable A j) (y : ActualTable A j),
    passes J.D hj b x → In (rows (combine x y)) A.box.sites →
      J.G.ImageAt call J.D hj x y (J.output hj (combine x y))

variable {H : LiftLaw A}
include call

theorem image (hJ : J.Represents H) (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hμ : exp (-(b^6)) ≤ A.μ) (hd : J.Decodes call b) :
    H.ImageLaw call b := by
  refine ⟨hμ,J.G,J.D,?_⟩
  intro j hj V hv
  refine ⟨J.output hj,J.fiber_data hJ call hb hE hj hv,?_⟩
  intro x hx h y hy
  exact hd j hj x y h (actual_inside hv hx hy)

theorem comparison (hJ : J.Represents H) (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hμ : exp (-(b^6)) ≤ A.μ) (ha : DualBounds A b) (hd : J.Decodes call b) :
    H.Comparison call b :=
  image_comparison call hb hE ha (J.image call hJ hb hE hμ hd)

end Presentation
end LiftLaw
end DN
end FourTerm
