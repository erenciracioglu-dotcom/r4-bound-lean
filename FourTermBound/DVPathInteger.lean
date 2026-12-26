module

public import FourTermBound.DVTrackedOutput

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


lemma path_read (row : Pt d) :
    readHeight A row (R.R.site z) =
      ∑ m, atMono (A.homogeneous z) m *
        readRow row (nearestAt A (A.coefficients call R.R.inputs) m) := by
  have he (k) := (H.path_poly call hc hd ha hr hz k).1
  simp only [readHeight,he,readZ_at,readRow,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma path_digit (i : Sheets A β) :
    readHeight A (H.large.rowsFor i) (R.R.site z) =
      ∑ m, atMono (A.homogeneous z) m *
        Lottery.words A (ticket G (A.coefficients call R.R.inputs)) m i := by
  have he := H.ticket_digits call hc (H.drawn_live call hc hd ha hr)
  rw [← H.sheets,H.path_read call hc hd ha hr hz,← H.draws,he]
  rfl

lemma path_omitted (i : Fin A.o) : readHeight A (A.O i) (R.R.site z) = 0 := by
  have h := H.path_digit call hc hd ha hr hz (.inr (.inl i))
  simpa only [Lottery.rowsFor,Lottery.words,Sum.elim_inl,Sum.elim_inr,mul_zero,
    sum_const_zero] using h

lemma path_left (i : Fin A.large.a) :
    sheetAt A (.inl i) (R.R.site z) = A.large.R.products (z ∘ firstAt A) i := by
  have h := H.path_digit call hc hd ha hr hz (.inr (.inr (.inl i)))
  apply h.trans
  simp only [Lottery.words,Sum.elim_inl,Sum.elim_inr,actualInput]
  rw [specified_sum,Blocks.products,A.large.origin]
  simp [at_mon,Chart.homogeneous]

lemma path_right (i : Fin A.small.a) :
    sheetAt A (.inr i) (R.R.site z) = A.small.R.products (z ∘ lastAt A) i := by
  have h := H.path_digit call hc hd ha hr hz (.inr (.inr (.inr i)))
  apply h.trans
  simp only [Lottery.words,Sum.elim_inr,actualInput]
  rw [specified_sum,Blocks.products,A.small.origin]
  simp [at_mon,Chart.homogeneous]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
