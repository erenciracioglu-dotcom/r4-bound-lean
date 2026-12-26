module

public import FourTermBound.DVDiscreteLaw
public import FourTermBound.DVRowDeck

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

variable {z z' : Pos j → ℝ} {r : ℝ}


lemma narrow (hb : 100 ≤ B p) (m : Mono n) :
    R.amount m * (|R.center m| + R.half m) ≤ 2 * exp (-B p) := by
  have hp := exp_pos (-B p)
  by_cases hr : m=mon none none
  · subst m
    rw [center,ite_eq_right R.at_root,half,ite_eq_left rfl,amount,
      ite_eq_left (show R.prominent (mon none none) from Or.inl rfl),abs_zero]
    linarith only [hp]
  rw [amount,prominent,or_iff_right hr,center,half,ite_eq_right hr]
  split
  · rw [abs_of_pos hp]
    linarith only [hp]
  rw [abs_zero,zero_add,mul_one]
  exact (exp_le_exp.mpr (neg_le_neg (E_size hb).1)).trans (by linarith only [hp])

lemma coeff_size (hb : 100 ≤ B p) (m : Mono n) (hy : 0 < Y)
    {x : ℝ} (hx : |x| ≤ R.unit Y m * (|R.center m| + R.half m)) :
    |x| * R.length m ≤ Y * (2*exp (-B p)) := by
  apply (mul_le_mul_of_nonneg_right hx (R.length_pos m).le).trans
  rw [unit,mul_right_comm,div_mul_cancel₀ _ (R.length_pos m).ne',mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.narrow hb m) hy.le

lemma tent_size {x c h : ℝ} (hh : 0 < h) (hx : tent h (x-c) ≠ 0) :
    |x| ≤ |c|+h := by
  have hl : |x-c| < h := lt_of_not_ge fun h' => hx (tent_off hh h')
  linarith only [hl,abs_sub_abs_le_abs_sub x c]

theorem real_size (hb : 100 ≤ B p) {z : Mono n → ℝ} (hz : R.realInput z ≠ 0) (m : Mono n) :
    |z m| * R.length m ≤ 2*exp (-B p) := by
  have hc : tent (R.half m) (z m/R.unit 1 m-R.center m) ≠ 0 := by
    intro h
    apply hz
    refine prod_eq_zero (mem_univ m) ?_
    rw [Stretch.adjust,realBump,Offset.bump,h,zero_div,zero_div]
  have hh := tent_size (R.profile hb le_rfl m).pos hc
  rw [abs_div,abs_of_pos (R.unit_one m),div_le_iff₀ (R.unit_one m),mul_comm] at hh
  simpa only [one_mul] using R.coeff_size hb m one_pos hh

theorem int_size (hb : 100 ≤ B p) (hy : 0 < Y) {z : Word n} (hz : R.price Y z ≠ 0)
    (m : Mono n) : |(z m:ℝ)| * R.length m ≤ Y*(2*exp (-B p)) := by
  have hd : 0 < R.unit Y m := div_pos (mul_pos hy (R.amount_pos _)) (R.length_pos _)
  have hc : tent (R.unit Y m * R.half m) ((z m:ℝ) - R.unit Y m * R.center m) ≠ 0 := by
    intro h
    apply hz
    refine prod_eq_zero (mem_univ m) ?_
    rw [atoms,Offset.weight,h,zero_div]
  apply R.coeff_size hb m hy
  have hh := tent_size (mul_pos hd (R.profile hb le_rfl m).pos) hc
  rw [abs_mul,abs_of_pos hd,← mul_add] at hh
  exact hh

end CoeffRow
end DN
end FourTerm
