module

public import FourTermBound.DVChartTrace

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
variable (a' : Axis A → ℤ) (v : Vec d)

variable (R : Pt A.a → Vec A.a → ℝ)

variable (hd : H.Rows) (ha : H.Aligned) {v v' : Vec d}

lemma deck_read (v : Vec d) : H.modPart v = Smoothing.linear A.deck (near v) := by
  funext i
  obtain ⟨i,rfl⟩ := H.ordering.surjective i
  unfold modPart
  rcases i with i|i
  · rw [Reindex.join_left,Pi.neg_apply,Code.label,neg_neg,G.deck]
    rfl
  rw [Reindex.join_right,gridPart,digit,H.sheets]
  rfl

include H in
lemma marked_read :
    marked G a' v ↔ Smoothing.linear A.O (near v) = 0 ∧
      ∀ i, readRow (dual A i) (near v) = a' i := by
  rw [marked]
  constructor
  · intro hm
    constructor
    · funext i
      have h := congrFun hm (.inr (.inl i))
      rw [digit,H.sheets] at h
      exact h.symm
    intro i
    have h := congrFun hm (.inr (.inr i))
    rw [digit,H.sheets] at h
    exact h.symm
  rintro ⟨ho,hv⟩
  funext i
  rcases i with i|i|i
  · rfl
  · rw [digit,H.sheets]
    exact (congrFun ho i).symm
  rw [digit,H.sheets]
  exact (hv i).symm

include hd
lemma digit_read (hv : U.W.mem v) (i : Sheets A β) :
    (G.code.digit (near v) i:ℝ) = -rowValue (G.code.sheet i) (v - lift (near v)) := by
  have h := hd.zero i _ hv
  simp only [rowValue] at h
  simp only [digit,readRow,Int.cast_sum,Int.cast_mul,rowValue,Pi.sub_apply,
    lift,mul_sub,sum_sub_distrib,h,zero_sub,neg_neg]

include call ha
lemma grid_read (hv : U.W.mem v) (i : β) :
    H.large.size i * mat A.row (arg v (chartWidth (B p) w)) (H.large.loc i) =
      (gridPart G v i:ℝ) := by
  rw [ha,DN.coordinate,gridPart,H.digit_read hd hv,H.sheets]
  change _ = -rowValue (A.deck (H.large.loc i)) (v-lift (near v))
  rw [mul_div_cancel₀ _ (H.large.size_pos i).ne']
  simp only [rowValue,arg,mul_sum,← mul_div_assoc,mul_div_cancel₀ _ call.dm_prices.hv.ne']
  rfl

theorem real_read (hv : U.W.mem v) :
    H.realPart v = mat A.row (arg v (chartWidth (B p) w)) := by
  funext i
  obtain ⟨i,rfl⟩ := H.ordering.surjective i
  unfold realPart
  rcases i with i|i
  · rw [Reindex.join_left,G.coordinate]
    rfl
  rw [Reindex.join_right,FiberSum.scaled,← H.grid_read call hd ha hv i,
    mul_div_cancel_left₀ _ (H.large.size_pos i).ne']
  rfl
end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
