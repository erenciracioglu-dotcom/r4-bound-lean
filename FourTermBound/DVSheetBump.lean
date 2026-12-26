module

public import FourTermBound.DVLawMotion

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

def interval (h : ℝ) := Icc ⌈-h⌉ ⌊h⌋

lemma mem (z : ℤ) : z ∈ interval h ↔ |(z:ℝ)| ≤ h := by
  rw [interval,mem_Icc,Int.ceil_le,Int.le_floor,abs_le]

lemma size (hh : 1 ≤ h) : ((interval h).card:ℝ) ≤ 3*h := by
  have hz : (0:ℤ) ∈ interval h := (mem _).mpr (by simp;linarith only [hh])
  obtain ⟨hl,hu⟩ := mem_Icc.mp hz
  have hi : 0 ≤ ⌊h⌋+1-⌈-h⌉ := by omega
  have he : ((interval h).card:ℝ) = (⌊h⌋:ℝ)+1-(⌈-h⌉:ℝ) := by
    rw [interval,Int.card_Icc]
    exact_mod_cast Int.toNat_of_nonneg hi
  linarith only [he,Int.floor_le h,Int.le_ceil (-h),hh]

def mass (h : ℝ) := ∑ z ∈ interval h, tent h (z:ℝ)

lemma lower (hh : 0 < h) : h/4 ≤ mass h := by
  have hs : shifts 1 h 1 = interval h := by
    ext z
    simp [mem_shifts,mem]
  simpa only [mass,hs,Nat.cast_one,mul_one,one_mul,div_one] using
    single_lower (s:=1) (q:=1) one_pos hh Nat.one_pos

lemma positive (hh : 0 < h) : 0 < mass h :=
  (show 0 < h/4 by positivity).trans_le (lower hh)

def law (hh : 0 < h) : Rule ℤ where
  nodes := interval h
  weight z := tent h (z:ℝ) / mass h
  pos z _ := div_nonneg (tent_range hh _).1 (positive hh).le
  total := by
    simp only [div_eq_mul_inv,← sum_mul]
    exact (mul_inv_cancel₀ (positive hh).ne').le

lemma apply_law (hh : 0 < h) (g : ℤ → ℝ) :
    (law hh).apply g = (∑ z ∈ interval h, tent h (z:ℝ) * g z)/mass h := by
  simp only [Rule.apply,law,div_eq_inv_mul,mul_assoc,mul_sum]

lemma full (hh : 0 < h) : (law hh).apply (fun _ => 1) = 1 := by
  rw [apply_law]
  simp only [mul_one]
  exact div_self (positive hh).ne'

end Bump
end DN
end FourTerm
