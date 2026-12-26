module

public import FourTermBound.DVNodeTent
public import FourTermBound.DVIntegerRange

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

namespace Offset
variable {c h : ℝ}


def norm (D c h : ℝ) := ∑ n ∈ interval (3*D), tent h ((n:ℝ)-c)
def weight (D c h : ℝ) (n : ℤ) := tent h ((n:ℝ)-c) / norm D c h

lemma mass_lower (hd : 1 ≤ D) (hh : 2 ≤ h) (hu : |c|+h ≤ 2*D) :
    h/4 ≤ norm D c h := by
  let s := Icc ⌈c-h/2⌉ ⌊c+h/2⌋
  have hp : 0 < h := by linarith only [hh]
  have hs (n : ℤ) (hn : n ∈ s) : |(n:ℝ)-c| ≤ h/2 := by
    rw [abs_le]
    rw [show s=Icc ⌈c-h/2⌉ ⌊c+h/2⌋ from rfl,mem_Icc,Int.ceil_le,Int.le_floor] at hn
    constructor <;> linarith only [hn]
  have hsub : s ⊆ interval (3*D) := by
    intro n hn
    apply (int_mem _).mpr
    linarith only [abs_sub_abs_le_abs_sub (n:ℝ) c, hs n hn,hd,hu,hh]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => (tent_range hp ((i:ℝ)-c)).1))
  apply le_trans (b:=∑ _n ∈ s, (1:ℝ)/2)
  · rw [sum_const,nsmul_eq_mul]
    have hl : c+h/2-(c-h/2)-1 ≤ (s.card:ℝ) := DN.floor_count _ _
    linarith only [hl,hh]
  apply sum_le_sum
  intro n hn
  apply le_trans _ (le_max_right _ _)
  have hdv : |(n:ℝ)-c|/h ≤ 1/2 := (div_le_iff₀ hp).mpr (by linarith only [hs n hn])
  linarith only [hdv]

theorem sample (hd : 1 ≤ D) (ha : 0 ≤ a) (ht : 2 ≤ h)
    (hu : |c|+h ≤ 2*D) (hl : D ≤ exp a*h) :
    Sample D (2*a+3) (weight D c h) := by
  have hh : 0 < h := by linarith only [ht]
  have hm0 := mass_lower hd ht hu
  have hm : 0 < norm D c h := by linarith only [hh,hm0]
  have he : D ≤ exp a * (4*norm D c h) := hl.trans
    (mul_le_mul_of_nonneg_left (by linarith only [hm0]) (exp_pos a).le)
  have hc : 4 * exp (2*a) ≤ exp (2*a+3) := by
    rw [exp_add,mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 3]) (exp_pos _).le
  refine ⟨hd,fun k => div_nonneg (tent_range hh _).1 hm.le,?_,?_,?_,?_⟩
  · intro n hn
    have ho : h ≤ |(n:ℝ)-c| := by linarith only [hu,hn,abs_sub_abs_le_abs_sub (n:ℝ) c]
    rw [weight,tent_off hh ho,zero_div]
  · intro n
    rw [weight,← mul_div_assoc,div_le_iff₀ hm]
    apply (mul_le_of_le_one_right (by linarith only [hd]) (tent_range hh _).2).trans
    apply he.trans
    rw [← mul_assoc,mul_comm (exp a)]
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left
      (exp_monotone (by linarith only [ha] : a ≤ 2*a)) (by norm_num : (0:ℝ) ≤ 4)).trans hc) hm.le
  · intro n
    have hs := tent_lip hh (((n+1:ℤ):ℝ)-c) ((n:ℝ)-c)
    rw [Int.cast_add,Int.cast_one,sub_sub_sub_cancel_right,add_sub_cancel_left,abs_one] at hs
    simp only [weight,Int.cast_add,Int.cast_one,← sub_div,abs_div,abs_of_pos hm]
    apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hs hm.le) (sq_nonneg _)).trans
    rw [show 1 / h / norm D c h = 1 / (h*norm D c h) by field_simp,← mul_div_assoc,mul_one,
      div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [pow_two,two_mul,exp_add]
    exact (mul_le_mul hl he (zero_lt_one.trans_le hd).le (by positivity)).trans_eq (by ring)
  simp only [weight,← Finset.sum_div]
  exact div_self hm.ne'

end Offset
end LinearMesh
end FiberSum
end FourTerm
