module

public import FourTermBound.DVSeriesDenom

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Hat
open Cubes.Count
variable {M j q : ℕ} {x y a b h r : ℝ} {k : ℤ}

def line (k : ℤ) (x : ℝ) := max 0 (1-|x-k|)

lemma nn (k : ℤ) (x : ℝ) : 0 ≤ line k x := le_max_left _ _
lemma cap (k : ℤ) (x : ℝ) : line k x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (abs_nonneg _))

lemma close (hx : line k x ≠ 0) : |x-k| < 1 := by
  by_contra! h
  exact hx (max_eq_left (by linarith))

lemma lip (k : ℤ) (x y : ℝ) : |line k x-line k y| ≤ |x-y| := by
  have h := abs_abs_sub_abs_le (x-(k:ℝ)) (y-k)
  rw [sub_sub_sub_cancel_right] at h
  rw [abs_le] at h ⊢
  unfold line
  rw [max_def,max_def]
  split_ifs <;> constructor <;> linarith [abs_nonneg (x-y)]

def pair (x : ℝ) := ({⌊x⌋,⌊x⌋+1} : Finset ℤ)

lemma covers (hx : line k x ≠ 0) : k ∈ pair x := by
  obtain ⟨hl,hu⟩ := abs_lt.mp (close hx)
  have h₁ : (⌊x⌋:ℤ) < k+1 := by
    have he : (⌊x⌋:ℝ) < k+1 := by linarith only [hu,Int.floor_le x]
    exact_mod_cast he
  have h₂ : k < ⌊x⌋+2 := by
    have he : (k:ℝ) < (⌊x⌋:ℝ)+2 := by linarith only [hl,Int.lt_floor_add_one x]
    exact_mod_cast he
  simp only [pair,mem_insert,mem_singleton]
  omega

lemma pair_sum (x : ℝ) : ∑ k ∈ pair x, line k x = 1 := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  rw [pair,sum_insert (by simp),sum_singleton,line,line,Int.cast_add,Int.cast_one,
    abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂.le),
    max_eq_right (by linarith),max_eq_right (by linarith)]
  ring

lemma line_sum (s : Finset ℤ) (x : ℝ) :
    ∑ k ∈ s, line k x = ∑ k ∈ s ∩ pair x, line k x := by
  symm
  exact sum_subset inter_subset_left (fun _ hk hn => by
    by_contra hh
    exact hn (mem_inter.mpr ⟨hk,covers hh⟩))

lemma sum_cap (s : Finset ℤ) (x : ℝ) : ∑ k ∈ s, line k x ≤ 1 := by
  rw [line_sum]
  exact (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => nn _ _)).trans_eq
    (pair_sum x)

end Cubes.Hat
end FourTerm
