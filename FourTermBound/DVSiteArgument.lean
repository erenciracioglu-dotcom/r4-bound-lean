module

public import FourTermBound.DVArgumentBounds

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
variable {a₀ : Axis A → ℤ} {x₀ : Pt I.n} {m₀' : Pt A.a}

open Geometry
variable (hc : H.Columns) (hd : H.Rows) (ha : H.Aligned)

include call hd

lemma site_digit (x : Pt I.n) (i : Sheets A β) :
    (G.code.digit (height A x) i:ℝ) = -rowValue (G.code.sheet i) (error A x) := by
  have h := hd.zero i _ (center_inside (A:=A) call x)
  rw [error_eq]
  simp only [rowValue] at h
  simp only [digit,readRow,Int.cast_sum,Int.cast_mul,rowValue,
    Pi.sub_apply,lift,mul_sub,sum_sub_distrib] at h ⊢
  rw [h,zero_sub,neg_neg]

include ha

lemma site_large (x : Pt I.n) (i : β) :
    H.large.size i * mat A.row (normalizedError A x) (H.large.loc i) =
      (G.code.digit (height A x) (.inl i):ℝ) := by
  have hv := call.dm_prices.hv
  rw [ha,DN.coordinate,H.site_digit call hd,H.sheets]
  change _ = -rowValue (A.deck (H.large.loc i)) (error A x)
  rw [mul_div_cancel₀ _ (H.large.size_pos i).ne']
  simp only [rowValue,normalizedError,mul_sum,← mul_div_assoc,mul_div_cancel₀ _ hv.ne']

lemma site_vector (x : Pt I.n) (ho : ∀ i, readRow (A.O i) (height A x) = 0)
    (hv : ∀ i, readRow (dual A i) (height A x) = a₀ i) :
    H.largeVector (mat A.row (normalizedError A x)) a₀ = lift (G.code.digit (height A x)) := by
  funext i
  rcases i with i|i|i
  · exact H.site_large call hd ha x i
  · simp [largeVector,lift,digit,H.sheets,Lottery.rowsFor,ho]
  simp [largeVector,lift,digit,H.sheets,Lottery.rowsFor,hv]

theorem real_agrees (x : Pt I.n) (ho : ∀ i, readRow (A.O i) (height A x) = 0)
    (hv : ∀ i, readRow (dual A i) (height A x) = a₀ i) :
    H.realArg (mat A.row (normalizedError A x)) a₀ = normalizedError A x := by
  have h := G.code.residual_identity (center_inside (A:=A) call x) (height A x)
  rw [← error_eq] at h
  have he : mat A.row (normalizedError A x) ∘ J.loc = J.axes.coords (error A x) :=
    funext fun i => (G.coordinate _ i).symm
  funext k
  rw [realArg,H.site_vector call hd ha x ho hv,he]
  exact congrArg (fun y => y k / chartWidth (B p) w) h

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
