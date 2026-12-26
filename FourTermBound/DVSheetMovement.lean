module

public import FourTermBound.DVCoeffMove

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

def digitScale : Sheets A β → ℝ :=
  Sum.elim H.large.size (Sum.elim A.N (scale A))

structure Rows : Prop where
  zero : ∀ i, ∀ z, U.W.mem z → rowValue (G.code.sheet i) z = 0
  size : ∀ i, (∑ k, |(G.code.sheet i k:ℝ)|)*chartWidth (B p) w ≤
    H.digitScale i * exp (B p^6)

lemma digit_nn (i) : 0 ≤ H.digitScale i := by
  rcases i with i|o|a
  · exact (H.large.size_pos i).le
  · exact (A.omitted o).1.le
  exact scale_nn A a

variable (hd : H.Rows)
include hd

lemma dual_bounds (hb : B p ≤ b) : DualBounds A b := by
  constructor
  · intro i
    have h := hd.zero (.inr (.inr i))
    rw [H.sheets] at h
    exact h
  intro i
  have h := hd.size (.inr (.inr i))
  rw [H.sheets] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (exp_monotone (pow_le_pow_left₀ (by linarith only [A.big]) hb 6)) (scale_nn A i))

lemma digit_error (i) (L : A.Coeff) (m) :
    (G.digitAt L m i:ℝ) = -rowValue (G.code.sheet i) (errorAt A L m) := by
  have h := hd.zero i _ (centered_inside L m)
  simp only [rowValue] at h
  simp only [digitAt,digit,readRow,Int.cast_sum,Int.cast_mul,rowValue,errorAt,
    Pi.sub_apply,lift,mul_sub,sum_sub_distrib,h,zero_sub,neg_neg]

include call

lemma digit_move (hl : A.charted L) (hr : 0 ≤ r) (hm : DM.congruent 2 L L' r)
    (i : Sheets A β) (m : Mono A.total) :
    |(G.digitAt L m i:ℝ)-G.digitAt L' m i| ≤ H.digitScale i*(exp (10*P p)*r) := by
  have hv : 0 < chartWidth (B p) w := mul_pos (exp_pos _) call.width
  have he (k) : |errorAt A L m k - errorAt A L' m k| ≤
      chartWidth (B p) w * (exp (8*P p)*r) := by
    have hh := move_normalized call hl hr hm m k
    rw [← sub_div,abs_div,abs_of_pos hv,div_le_iff₀ hv,mul_comm] at hh
    exact hh
  rw [H.digit_error hd,H.digit_error hd,neg_sub_neg,abs_sub_comm]
  simp only [rowValue,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  simp only [abs_mul]
  apply (sum_le_sum (s:=univ) fun k _ =>
    mul_le_mul_of_nonneg_left (he k) (abs_nonneg (G.code.sheet i k:ℝ))).trans
  rw [← sum_mul,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (hd.size i) (by positivity)).trans
  rw [mul_assoc,← mul_assoc (exp _),← exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (exp_monotone (by linarith only [call.power_P (by decide : 6 ≤ 10^25),call.high_P]))
    hr) (H.digit_nn i)

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
