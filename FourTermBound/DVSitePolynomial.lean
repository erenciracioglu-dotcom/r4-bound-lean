module

public import FourTermBound.DVTrackedLaw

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

include call hc

lemma evaluate_input (u : Inputs A) (hl : J.input (A.coefficients call u) ≠ 0)
    {z : Pt A.total} (hz : z ∈ A.box.sites) (k : Fin d) :
    let v := atMono (A.homogeneous z)
    let X := A.coefficients call u
    height A (A.place u z) k = readZ v (nearestAt A X) k ∧
    error A (A.place u z) k = readR v (errorAt A X) k ∧
    |error A (A.place u z) k| ≤ chartWidth (B p) w/10 := by
  let v := atMono (A.homogeneous z)
  let X := A.coefficients call u
  have ht : readR v (errorAt A X) k = readR v (centeredAt A X) k -
      (readZ v (nearestAt A X) k:ℝ) := by
    simp only [errorAt,readR_at,readZ_at,Int.cast_sum,Int.cast_mul,Pi.sub_apply,lift,
      mul_sub,sum_sub_distrib]
  have he : readR v (centeredAt A X) k = (U.C k).eval (A.place u z) - A.b k := by
    rw [centered_value,A.observed,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  rw [he] at ht
  have hs : |readR v (errorAt A X) k| ≤ chartWidth (B p) w/10 :=
    H.small_error call hc hl (site_allowed hz) k
  have hj : height A (A.place u z) k = readZ v (nearestAt A X) k := by
    apply nearest_eq
    rw [← ht]
    exact hs.trans_lt (by linarith only [(chart_bounds A.big call.width).2,call.narrow])
  have hh : error A (A.place u z) k = readR v (errorAt A X) k := by
    rw [ht,← hj]
    rfl
  exact ⟨hj,hh,hh.symm ▸ hs⟩

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
