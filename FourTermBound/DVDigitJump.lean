module

public import FourTermBound.DVScaledTent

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

lemma axis_short (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) :
    (allRow (A:=A) D i).Short := by
  intro k
  apply (A.upper_side k).trans
  rw [← time_eq,← exp_nat_mul]
  norm_num

lemma integer_gap {m n : ℤ} (h : m ≠ n) : 1 ≤ |(m:ℝ) - n| := by
  have hh : 0 < |m - n| := abs_pos.mpr (sub_ne_zero.mpr h)
  have ht : 1 ≤ |m-n| := by omega
  exact_mod_cast ht

include call

omit call in
lemma low_range : thresholdLarge p = exp (10000*P p) := by
  rw [thresholdLarge,← time_eq,← exp_nat_mul]
  norm_num

lemma jump_cost (hr : 0 ≤ r) (hs : Y ≤ exp (10000*P p)) {x y : ℤ} (hne : x ≠ y)
    (hm : |(x:ℝ)-y| ≤ Y*(exp (10*P p)*r)) : 1 ≤ exp (P p^2)*r := by
  apply ((integer_gap hne).trans hm).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  apply (mul_le_mul_of_nonneg_right hs (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [call.high_P,mul_le_mul_of_nonneg_right (very_large call)
    (by linarith only [call.high_P] : 0 ≤ P p)]

lemma jump_bound {x y : ℝ} (hr : 0 ≤ r)
    (hx : |x| ≤ exp (P p^3)) (hy : |y| ≤ exp (P p^3))
    (h : x ≠ y → 1 ≤ exp (P p^2)*r) : PairBound (P p^4) r x y := by
  have hp : 100 ≤ P p := by linarith only [call.high_P]
  have he : exp (P p^3) ≤ exp (P p^4) :=
    increase hp (by decide)
  refine ⟨hx.trans he,hy.trans he,?_⟩
  by_cases hh : x = y
  · rw [hh,sub_self,abs_zero]; positivity
  apply ((abs_sub _ _).trans (add_le_add hx hy)).trans
  rw [← two_mul]
  apply (le_mul_of_one_le_right (by positivity) (h hh)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hr
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hp (by decide : 2 < 3),power_step hp (by decide : 3 < 4),
    one_le_pow₀ (by linarith only [hp] : 1 ≤ P p) (n:=2)]

end LiftLaw
end DN
end FourTerm
