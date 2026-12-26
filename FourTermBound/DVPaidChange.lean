module

public import FourTermBound.DVDigitJump
public import FourTermBound.DVScaledRow
public import FourTermBound.DVTicketPrice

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



open CoeffRow

open DM
attribute [local irreducible] thresholdLarge wideCase

open FiberSum.Cover

variable {Y r : ℝ}
include call

lemma low_cap (i : Fin A.a) (hy : (T p:ℝ)^1000 ≤ Y) (hh : ¬ wideCase p Y)
    (z : Word A.total) : |scaledPaid (A:=A) D i Y z| ≤ exp (P p^3) := by
  have hl : Y ≤ exp (10000*P p) := by
    rw [← low_range]
    rw [wideCase] at hh
    exact le_of_not_gt hh
  have hp := (pow_pos (time_pos p) 1000).trans_le hy
  rw [scaledPaid,abs_mul,abs_of_pos (pow_pos hp _)]
  have hc : |paid (A:=A) D i Y z| ≤ 1 := by
    rw [paid,bigWeight,ite_eq_right hh]
    split
    · exact (pureRow (A:=A) D i).price_cap call (pure_wide i hy) _
    rw [abs_zero]
    exact zero_le_one
  apply (mul_le_of_le_one_right (pow_pos hp _).le hc).trans
  apply (pow_le_pow_left₀ hp.le hl _).trans
  rw [← exp_nat_mul,exp_le_exp]
  apply (mul_le_mul_of_nonneg_right (num_words call (A.parameters.dim call))
    (by linarith only [call.high_P] : 0 ≤ 10000*P p)).trans
  linarith only [mul_le_mul_of_nonneg_right (very_large call) (sq_nonneg (P p)),
    sq_nonneg (P p)]

lemma high_price (i : Fin A.a) (hh : wideCase p Y) (z : Word A.total) :
    paid (A:=A) D i Y z = (allRow (A:=A) D i).price Y z := by
  simp only [paid,bigWeight,bigPool,hh,ite_true]
  split
  · rfl
  next hz => exact ((allRow (A:=A) D i).price_away call (enough_wide i hh.le) _ hz).symm

theorem paid_pair (i : Fin A.a) (hy : (T p:ℝ)^1000 ≤ Y) (hr : 0 ≤ r)
    {z z' : Word A.total} (hm : ∀ m, |(z m:ℝ)-z' m| ≤ Y*(exp (10*P p)*r)) :
    PairBound (P p^4) r (scaledPaid (A:=A) D i Y z) (scaledPaid (A:=A) D i Y z') := by
  by_cases hh : wideCase p Y
  · rw [scaledPaid,scaledPaid,high_price call i hh,high_price call i hh]
    exact (allRow (A:=A) D i).price_pair call (axis_short D i) (A.parameters.dim call)
      ((pow_pos (time_pos _) _).trans_le hy) (enough_wide i hh.le) hr hm
  apply jump_bound call hr (low_cap call i hy hh z) (low_cap call i hy hh z')
  intro hne
  have he : z ≠ z' := fun h => hne (by rw [h])
  obtain ⟨m,ht⟩ := Function.ne_iff.mp he
  exact jump_cost call hr ((le_of_not_gt (show ¬ thresholdLarge p < Y by rwa [wideCase] at hh)).trans_eq
    (low_range (p:=p))) ht (hm m)

end LiftLaw
end DN
end FourTerm
