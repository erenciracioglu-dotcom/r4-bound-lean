module

public import FourTermBound.DVDecodeVector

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

include call hc in
theorem real_close {u u' : Vec A.a} (a : Axis A → ℤ) {r : ℝ} (hr : 0 ≤ r)
    (he : ∀ i, |u i-u' i| ≤ r) (k : Fin d) :
    |H.realArg u a k - H.realArg u' a k| ≤ 2*d*r := by
  have ht := columns_bound (w:=chartWidth (B p) w) J.axes.embed (fun _ => 1)
    ((u ∘ J.loc)-(u' ∘ J.loc)) hr (fun i => by rw [one_mul]; exact he _)
    (by simpa only [one_mul] using hc.along) k
  have hz := columns_bound G.code.extra H.sheetScale _ hr
    (H.largeVector_sub a hr he) hc.extra k
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  rw [realArg,realArg,← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,add_sub_add_comm]
  rw [map_sub,Pi.sub_apply] at ht hz
  apply (abs_add_le _ _).trans
  apply (add_le_add ht hz).trans
  rw [← add_mul,← add_mul,← Nat.cast_add,H.dimensions]
  exact le_of_eq (by ring)

theorem real_cont (a : Axis A → ℤ) : Continuous fun u => H.realArg u a := by
  have he : Continuous fun u : Vec A.a => H.largeVector u a := by
    apply continuous_pi
    rintro (i|i|i)
    · exact continuous_const.mul (continuous_apply _)
    · exact continuous_const
    exact continuous_const
  have hf := G.code.extra.continuous_of_finiteDimensional.comp he
  have hh := J.axes.embed.continuous_of_finiteDimensional.comp
    (show Continuous (fun u : Vec A.a => u ∘ J.loc) by
      apply continuous_pi; exact fun _ => continuous_apply _)
  apply continuous_pi
  intro k
  exact ((continuous_apply k).comp (hh.add hf)).div_const _

include call in
lemma center_inside (x : Pt I.n) : U.W.mem (value U.C x - A.b) :=
  by
    intro i
    have h : rowValue (U.W.rows i) (value U.C x) = 0 := call.ranked.inside x i
    have hh := A.center i
    simp only [rowValue,Pi.sub_apply,mul_sub,sum_sub_distrib] at h hh ⊢
    rw [h,hh,sub_self]

lemma error_eq (A : Chart p w U) (x : Pt I.n) :
    error A x = (value U.C x - A.b) - lift (height A x) := rfl

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
