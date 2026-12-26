module

public import FourTermBound.DVSitePolynomial
public import FourTermBound.DVProminent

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


include call hc hd ha
variable {R : Drawn A} (hr : R ∈ ((H.tracked call hc hd ha).law call).nodes)
  {z : Pt A.total} (hz : z ∈ A.box.sites)
include hr hz

lemma path_poly (k : Fin d) :
    let v := atMono (A.homogeneous z)
    let X := A.coefficients call R.R.inputs
    height A (R.R.site z) k = readZ v (nearestAt A X) k ∧
    error A (R.R.site z) k = readR v (errorAt A X) k ∧
    |error A (R.R.site z) k| ≤ chartWidth (B p) w/10 :=
  H.evaluate_input call hc _ (H.drawn_live call hc hd ha hr) hz k

lemma path_sum (i : Fin A.a) :
    mat A.row (normalizedError A (R.R.site z)) i =
      ∑ m, rowTerm A (A.coefficients call R.R.inputs) z i m := by
  have he (k) := (H.path_poly call hc hd ha hr hz k).2.1
  simp only [rowTerm,realized,mat,normalizedError,he,readR_at,Finset.sum_div,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun m _ => sum_congr rfl fun j _ => by ring

theorem path_output (hD : J.D.Clear) (i : Fin A.a) :
    |mat A.row (normalizedError A (R.R.site z)) i - R.D.out (theta A z) i| ≤
      4*B p^2*sigma p := by
  rw [H.path_sum call hc hd ha hr hz]
  have hh := H.faithful call hc hd ha hD hr
  exact retained_error call R.D hh.2.2.1 hh.2.2.2 hz i

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
