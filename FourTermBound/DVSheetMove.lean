module

public import FourTermBound.DVSheetBump

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
open Smoothing
namespace Bump
variable {h : ℝ} {q : ℕ}

variable {g : ℤ → ℝ}

lemma translate (hh : 0 < h) (v : ℤ) (hg : ∀ z, 0 ≤ g z) :
    (∑ z ∈ interval h, tent h ((z+v:ℤ):ℝ)*g (z+v)) ≤
      ∑ z ∈ interval h, tent h (z:ℝ)*g z := by
  let e : ℤ → ℤ := fun z => z+v
  have he : Function.Injective e := fun _ _ hx => add_right_cancel hx
  let s := (interval h).image e
  let f (z : ℤ) := tent h (z:ℝ)*g z
  change ∑ z ∈ interval h, f (e z) ≤ ∑ z ∈ interval h, f z
  rw [← sum_image he.injOn]
  have hv : ∑ z ∈ interval h, f z = ∑ z ∈ s ∪ interval h, f z :=
    sum_subset subset_union_right (fun z _ hz => by
      rw [mem] at hz
      simp only [f,tent_off hh (le_of_not_ge hz),zero_mul])
  rw [hv]
  exact sum_le_sum_of_subset_of_nonneg subset_union_left
    (fun z _ _ => mul_nonneg (tent_range hh _).1 (hg z))

theorem variation (hh : 1 ≤ h) (v : ℤ) (hg : ∀ z, 0 ≤ g z ∧ g z ≤ 1) (hp : 0 < h) :
    (law hp).apply (fun z => g (z+v)) ≤ (law hp).apply g + 12*|(v:ℝ)|/h := by
  have hw (z : ℤ) : tent h (z:ℝ)*g (z+v) ≤
      tent h ((z+v:ℤ):ℝ)*g (z+v) + |(v:ℝ)|/h := by
    have ht := (abs_le.mp (tent_lip hp (z:ℝ) ((z+v:ℤ):ℝ))).2
    rw [Int.cast_add,sub_add_cancel_left,abs_neg] at ht
    rw [← sub_le_iff_le_add',← sub_mul,Int.cast_add]
    exact (mul_le_mul_of_nonneg_right ht (hg _).1).trans
      (mul_le_of_le_one_right (by positivity) (hg _).2)
  rw [apply_law,apply_law]
  have he := sum_le_sum (s:=interval h) (fun z _ => hw z)
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at he
  have hc : ((interval h).card:ℝ) ≤ 12*mass h := by linarith only [lower hp,size hh]
  have hb := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ |(v:ℝ)|/h)
  have hm : 0 < mass h := positive hp
  apply (div_le_div_of_nonneg_right (he.trans
    (add_le_add (translate hp v fun z => (hg z).1) hb)) hm.le).trans
  rw [add_div]
  exact le_of_eq (by field_simp)

end Bump
end DN
end FourTerm
