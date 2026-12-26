module

public import FourTermBound.DVChartFees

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

open Geometry
lemma combine_mass {q vol c f g h v r z : ℝ} {a : Prop} [Decidable a]
    (he : vol * q = g * (h * z)) :
    r * (q * (if a then c * (v * vol * f) else 0)) =
      v * (c * (h * ((if a then r else 0) * f * g))) * z := by
  split
  · calc
      _ = r * c * v * f * (vol * q) := by ring
      _ = _ := by rw [he]; ring
  ring

include H call

theorem identify (hj : j ≤ 3) (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) :
    G.normalized hj (combine x y) Z =
      J.G.exactFactor J.D hj x y Z * ‖outputAtoms A (observed A Z) y‖ := by
  rw [Geometry.normalized,Kinds.exactFactor,factors_eq,H.partitions x y Z hj,H.fees,
    Whole.mass,H.volume,mul_pow,jacobianScale,cutoff]
  exact combine_mass (H.discrete_mass call x y Z)

theorem decodes (hs : G.Supported) (hb : B p ≤ b) (hE : b^100 ≤ E p) :
    J.Decodes call b := by
  intro j hj x y h hi u _
  exact (G.exact_output call hs hb hE h hi u).trans (H.identify call hj x y _)

theorem comparison {Q : LiftLaw A} (hq : J.Represents Q) (hs : G.Supported)
    (hb : B p ≤ b) (hE : b^100 ≤ E p) (hμ : exp (-(b^6)) ≤ A.μ) (ha : DualBounds A b) :
    Q.Comparison call b :=
  J.comparison call hq hb hE hμ ha (H.decodes call hs hb hE)

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
