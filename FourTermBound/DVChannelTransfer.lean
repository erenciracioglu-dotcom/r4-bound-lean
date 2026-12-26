module

public import FourTermBound.DVChannelJoint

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

namespace Kinds
variable (G : Kinds A) 

/-- DL (6) on the images in DO. The density is evaluated at the
coefficient tuple obtained from a supported spatial draw. The real and
large-axis outputs of the comparison law are specified in exactFactor.
The deterministic actual axes are evaluated by outputAtoms. -/
def ImageAt (call : Call p C δ w t I f U) (D : Products p A.a (DS.rest p A.a))
    (hj : j ≤ 3) (x : LongTable A j) (y : ActualTable A j) (F : A.Coeff → ℝ) :=
  ∀ u ∈ (A.prior call).nodes,
    let Z := siteTable (combine x y) u
    F (A.coefficients call u) = G.exactFactor D hj x y Z * ‖outputAtoms A (observed A Z) y‖

theorem projection (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ)
    (hv : DI.Slice b A.box V) (hx : x ∈ cubes j (longer (A:=A) V)) (h : passes D hj b x)
    (hy : y₀ ∈ cubes j (actual (A:=A) V))
    (hh : ∀ y ∈ cubes j (actual (A:=A) V), G.ImageAt call D hj x y (Φ (combine x y))) :
    Projection call V b Φ x y₀ (G.exactFactor D hj x) (G.commonFactor D hj x y₀) := by
  have hi := actual_inside hv hx hy
  refine ⟨G.regular call hb hE hμ h hi,?_,?_,?_⟩
  · intro y hy' he Z hz
    exact G.joint_error call hb hE hμ h (actual_inside hv hx hy') hi he hz
  · intro y _ _ Z _ hn
    exact assembled_support call hn
  exact fun y hy' _ => hh y hy'

end Kinds

/-- No uniform approximation or continuity of the coefficient weight
is required here. Only the exact density of the comparison law on the
evaluation cover and the chart volume and coordinate data are assumed. -/
def ImageLaw (H : LiftLaw A) (call : Call p C δ w t I f U) (b : ℝ) :=
  exp (-(b^6)) ≤ A.μ ∧
  ∃ (G : Kinds A) (D : Products p A.a (DS.rest p A.a)),
  ∀ (j : ℕ) (hj : j ≤ 3) (V : Progressions A.total), DI.Slice b A.box V →
    ∃ Φ, H.FiberData D hj b V Φ ∧
      ∀ x ∈ cubes j (longer (A:=A) V), passes D hj b x →
        ∀ y ∈ cubes j (actual (A:=A) V), G.ImageAt call D hj x y (Φ (combine x y))

variable {H : LiftLaw A}

theorem ImageLaw.projected (h : H.ImageLaw call b) (hb : B p ≤ b) (hE : b^100 ≤ E p) :
    H.Projected call b := by
  obtain ⟨hμ,G,D,h⟩ := h
  refine ⟨D,?_⟩
  intro j hj V hv
  obtain ⟨Φ,hΦ,hi⟩ := h j hj V hv
  refine ⟨Φ,hΦ,?_⟩
  intro x hx hh y hy
  exact ⟨_,_,G.projection call hb hE hμ hv hx hh hy (hi x hx hh)⟩

theorem image_comparison (hb : B p ≤ b) (hE : b^100 ≤ E p)
    (hd : DualBounds A b) (h : H.ImageLaw call b) : H.Comparison call b :=
  H.projected_comparison call hb hE hd (h.projected call hb hE)

end LiftLaw
end DN
end FourTerm
