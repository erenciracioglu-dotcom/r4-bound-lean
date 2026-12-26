module

public import FourTermBound.DVDigitGate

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

lemma discrete_scale (A : Chart p w U) : 0 ≤ Lottery.discreteScale A := by
  exact mul_nonneg (prod_nonneg fun i _ => (A.omitted i).1.le)
    (prod_nonneg fun i _ => scale_nn A i)

include call H

lemma scale_cap : Lottery.discreteScale A ≤ exp (1000*P p^2) := by
  have hu : Fintype.card (Fin A.o ⊕ Axis A) ≤ d := by
    simp only [Axis,Fintype.card_sum,Fintype.card_fin]
    have := A.dims
    omega
  have hd : (Fintype.card (Fin A.o ⊕ Axis A):ℝ) ≤ P p :=
    (Nat.cast_le.mpr hu).trans (call.capacity.trans call.B_P)
  have he : Lottery.discreteScale A =
      ∏ i : Fin A.o ⊕ Axis A, H.digitScale (.inr i) := by
    rw [Fintype.prod_sum_type]
    rfl
  rw [he]
  apply (prod_le_prod₀ (fun i _ => H.digit_nn _) (fun i _ => H.small_digit call i)).trans
  rw [prod_const,card_univ,← exp_nat_mul,exp_le_exp]
  exact (mul_le_mul_of_nonneg_right hd (by linarith only [call.high_P] : 0 ≤ 1000*P p)).trans_eq
    (by ring)

lemma prefactor_cap : |prefactor A| ≤ exp (P p^4) := by
  have hp := (exp_pos _).trans_le A.mass
  have hm : A.μ⁻¹ ≤ exp (P p/2) := by
    apply (inv_anti₀ (exp_pos _) A.mass).trans
    rw [neg_div,exp_neg,inv_inv]
  have hn := mul_nonneg (inv_pos.mpr hp).le (discrete_scale A)
  rw [prefactor,abs_of_nonneg (pow_nonneg hn _)]
  apply (pow_le_pow_left₀ hn (mul_le_mul hm (H.scale_cap call) (discrete_scale A)
    (exp_pos _).le) _).trans
  rw [← exp_add,← exp_nat_mul,exp_le_exp]
  have ht : 1 ≤ P p := by linarith only [call.high_P]
  apply (mul_le_mul_of_nonneg_right (num_words call (A.parameters.dim call))
    (by positivity : 0 ≤ P p / 2 + 1000*P p^2)).trans
  linarith only [mul_le_mul_of_nonneg_right (very_large call) (by positivity : 0 ≤ P p^3),
    pow_le_pow_right₀ ht (by decide : 2 ≤ 3),sq_nonneg (P p)]

end CoordinateData
end Presentation
end LiftLaw
end DN
end FourTerm
