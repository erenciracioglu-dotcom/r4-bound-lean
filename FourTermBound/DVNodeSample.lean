module

public import FourTermBound.DVLinearMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

structure Sample (D a : ℝ) (p : ℤ → ℝ) : Prop where
  scale : 1 ≤ D
  nn : ∀ k, 0 ≤ p k
  off : ∀ k : ℤ, 2*D < |(k:ℝ)| → p k = 0
  bound : ∀ k, D*p k ≤ exp a
  step : ∀ k, D^2*|p (k+1)-p k| ≤ exp a
  total : ∑ k ∈ interval (3*D), p k = 1

def interpolate (D : ℝ) (p : ℤ → ℝ) (x : ℝ) := D * blend p (D*x)

lemma int_mem (k : ℤ) : k ∈ interval x ↔ |(k:ℝ)| ≤ x := by
  rw [interval,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

namespace Sample
variable (h : Sample D a p)
include h

lemma pos : 0 < D := zero_lt_one.trans_le h.scale

lemma out (n) (hn : n ∉ interval (3*D)) : p n = 0 := by
  rw [int_mem,not_le] at hn
  exact h.off n (by linarith only [hn,h.scale])

lemma weights (x : ℝ) :
    interpolate D p x = ∑ k ∈ interval (3*D), D * line k (D*x) * p k := by
  rw [interpolate,blend_finite h.out,Finset.mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

lemma val (n : ℤ) : interpolate D p ((n:ℝ)/D) = D*p n := by
  simp [interpolate,mul_div_cancel₀ _ h.pos.ne',blend]

lemma mass : ∑ n ∈ interval (3*D), interpolate D p ((n:ℝ)/D) = D := by
  simp only [h.val,← mul_sum,h.total,mul_one]

lemma nonneg (x) : 0 ≤ interpolate D p x := by
  rw [h.weights]
  exact sum_nonneg fun n _ => mul_nonneg (mul_nonneg h.pos.le (Cubes.Hat.nn _ _)) (h.nn n)

lemma cap (x) : |interpolate D p x| ≤ exp a := by
  rw [abs_of_nonneg (h.nonneg x),h.weights]
  apply (sum_le_sum (g:=fun n => line n (D*x)*exp a) ?_).trans
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (exp_pos _).le (sum_cap _ _)
  intro n _
  rw [mul_comm D,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.bound _) (Cubes.Hat.nn _ _)

lemma lip (x y) : |interpolate D p x-interpolate D p y| ≤ exp a*|x-y| := by
  have hd := h.pos
  have hu (n) : |p (n+1)-p n| ≤ exp a / D^2 := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact h.step n
  rw [interpolate,interpolate,← mul_sub,abs_mul,abs_of_pos hd]
  apply (mul_le_mul_of_nonneg_left (blend_lip hu (D*x) (D*y)) hd.le).trans_eq
  rw [← mul_sub,abs_mul,abs_of_pos hd]
  field_simp

lemma vanish (x : ℝ) (hx : 3 < |x|) : interpolate D p x = 0 := by
  rw [h.weights]
  apply sum_eq_zero
  intro k _
  by_cases ht : line k (D*x) = 0
  · rw [ht,mul_zero,zero_mul]
  have he := (abs_sub_abs_le_abs_sub (D*x) (k:ℝ)).trans_lt (close ht)
  rw [abs_mul,abs_of_pos h.pos] at he
  rw [h.off k (by linarith only [mul_lt_mul_of_pos_left hx h.pos,he,h.scale]),mul_zero]

end Sample
end LinearMesh
end FiberSum
end FourTerm
