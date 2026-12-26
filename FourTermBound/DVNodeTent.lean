module

public import FourTermBound.DVNodeIntegral
public import FourTermBound.DVSheetBump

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

namespace Tent
open DN.Bump
variable {h : ℝ}

theorem apply_law (hh : 0 < h) (hu : h ≤ 2*D) (F : ℤ → ℝ) :
    (law hh).apply F =
      ∑ k ∈ FiberSum.interval (3*D), (law hh).weight k * F k := by
  apply sum_subset
  · intro k hk
    rw [int_mem]
    exact ((DN.Bump.mem k).mp hk).trans (by linarith only [hu,hh])
  intro k _ hk
  change k ∉ DN.Bump.interval h at hk
  rw [DN.Bump.mem,not_le] at hk
  simp only [law,tent_off hh hk.le,zero_div,zero_mul]

theorem sample (hd : 1 ≤ D) (ha : 0 ≤ a) (hh : 0 < h)
    (hu : h ≤ 2*D) (hl : D ≤ exp a*h) :
    Sample D (2*a+3) (law hh).weight := by
  have hm := positive hh
  have he : D ≤ exp a * (4*mass h) := hl.trans
    (mul_le_mul_of_nonneg_left (by linarith only [lower hh]) (exp_pos a).le)
  have hc : 4 * exp (2*a) ≤ exp (2*a+3) := by
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 3]) (exp_pos _).le
  refine ⟨hd,fun k => div_nonneg (tent_range hh _).1 hm.le,?_,?_,?_,?_⟩
  · intro n hn
    simp only [law,tent_off hh (hu.trans hn.le),zero_div]
  · intro n
    rw [law,← mul_div_assoc,div_le_iff₀ hm]
    apply (mul_le_of_le_one_right (by linarith only [hd]) (tent_range hh _).2).trans
    apply he.trans
    rw [← mul_assoc,mul_comm (exp a)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (exp_monotone (by linarith only [ha] : a ≤ 2*a)) (by norm_num : (0:ℝ) ≤ 4)).trans hc) hm.le
  · intro n
    have ht := tent_lip hh ((n+1:ℤ):ℝ) (n:ℝ)
    rw [Int.cast_add,Int.cast_one,add_sub_cancel_left,abs_one] at ht
    simp only [law,Int.cast_add,Int.cast_one,← sub_div,abs_div,abs_of_pos hm]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht hm.le) (sq_nonneg _)).trans
    rw [show 1 / h / mass h = 1 / (h*mass h) by field_simp,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [pow_two,two_mul,exp_add]
    exact (mul_le_mul hl he (zero_lt_one.trans_le hd).le (by positivity)).trans_eq (by ring)
  have ht := apply_law hh hu (fun _ => 1)
  simp only [full hh,mul_one] at ht
  exact ht.symm

end Tent
end LinearMesh
end FiberSum
end FourTerm
