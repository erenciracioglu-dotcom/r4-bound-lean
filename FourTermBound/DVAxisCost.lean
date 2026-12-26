module

public import FourTermBound.DVAllowed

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

def axisCost (p : ℕ) := 8 * B p^2 * exp (-B p)

lemma axis_sum (hb : 100 ≤ B p) (hn : (n:ℝ) ≤ B p) {Y : ℝ} (hy : 0 ≤ Y)
    (q : Mono n → ℝ) (h : ∀ m, |q m| ≤ Y * (2*exp (-B p))) :
    |∑ m, q m| ≤ Y * axisCost p := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun m _ => h m).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  have hm : (Fintype.card (Mono n):ℝ) ≤ 4*B p^2 := by
    apply (Nat.cast_le (α:=ℝ) |>.mpr mon_count).trans
    rw [Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    have hc : (n:ℝ)+1 ≤ 2*B p := by linarith only [hn,hb]
    exact (pow_le_pow_left₀ (by positivity) hc 2).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ Y*(2*exp (-B p)))).trans_eq
    (by unfold axisCost; ring)

lemma int_sum (R : CoeffRow p n) (hb : 100 ≤ B p) (hn : (n:ℝ) ≤ B p)
    {Y : ℝ} (hy : 0 < Y) {z : Word n} (hz : R.price Y z ≠ 0)
    (u : Word n) (hu : ∀ m, |(u m:ℝ)| ≤ R.length m) :
    |((∑ m, u m * z m : ℤ):ℝ)| ≤ Y * axisCost p := by
  rw [Int.cast_sum]
  apply axis_sum hb hn hy.le
  intro m
  rw [Int.cast_mul,abs_mul,mul_comm]
  exact (mul_le_mul_of_nonneg_left (hu m) (abs_nonneg _)).trans (R.int_size hb hy hz m)

lemma read_extended (e : Fin n → Fin l) (u : Word l) (z : Word n) :
    ∑ m, u m * extendWord e z m = ∑ m, u (renamed e m) * z m := by
  simp only [extendWord,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_sum]
  rw [sum_comm]
  simp [unitAt]

variable {u : Word A.total}

include call in
lemma real_sum (i : Fin A.a) {z : Mono A.total → ℝ}
    (hz : (allRow (A:=A) D i).realInput z ≠ 0) (hu : Allowed A u) :
    |∑ m, (u m:ℝ) * z m| ≤ axisCost p := by
  rw [← one_mul (axisCost p)]
  apply axis_sum A.big (A.parameters.dim call) zero_le_one
  intro m
  rw [abs_mul,mul_comm,one_mul]
  exact (mul_le_mul_of_nonneg_left (all_allowed hu D i m) (abs_nonneg _)).trans
    ((allRow (A:=A) D i).real_size A.big hz m)

end LiftLaw
end DN
end FourTerm
