module

public import FourTermBound.DVHatLine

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

def scale (M : ℕ) (x : ℝ) := 2*M*x

lemma pair_inside (M : ℕ) (hx : |x| ≤ 1/2) : pair (scale M x) ⊆ band (M+1) := by
  have hu : |scale M x| ≤ (M:ℝ) := by
    rw [scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(M:ℝ))]
    linarith only [mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) M)]
  obtain ⟨h₁,h₂⟩ := abs_le.mp hu
  have hl : -(M:ℤ) ≤ ⌊scale M x⌋ := Int.le_floor.mpr (by simpa using h₁)
  have hh : ⌊scale M x⌋ ≤ M := by exact_mod_cast (Int.floor_le _).trans h₂
  intro k hk
  simp only [pair,mem_insert,mem_singleton] at hk
  apply mem_Icc.mpr
  omega

lemma sum_one (M : ℕ) (hx : |x| ≤ 1/2) :
    ∑ k ∈ band (M+1), line k (scale M x) = 1 := by
  rw [line_sum,inter_eq_right.mpr (pair_inside M hx),pair_sum]

lemma support (hM : 2 ≤ M) (hk : k ∈ band (M+1)) (hx : line k (scale M x) ≠ 0) :
    |x| ≤ 1 := by
  have hm : 2 ≤ (M:ℝ) := by exact_mod_cast hM
  have h : |(k:ℝ)| ≤ (M:ℝ)+1 := by exact_mod_cast abs_le.mpr (mem_Icc.mp hk)
  have ht := (abs_sub_abs_le_abs_sub (scale M x) (k:ℝ)).trans (close hx).le
  rw [scale,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(M:ℝ))] at ht
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*(M:ℝ))).mp
  linarith only [hm,h,ht]

lemma doubled (M : ℕ) (x y : ℝ) :
    |scale M x-scale M y| = 2*M*|x-y| := by
  rw [scale,scale,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(M:ℝ))]

lemma near (hM : 0 < M) (hx : line k (scale M x) ≠ 0) (hy : line k (scale M y) ≠ 0) :
    |x-y| ≤ 1/M := by
  have ht := (abs_sub (scale M x-k) (scale M y-k)).trans
    (add_le_add (close hx).le (close hy).le)
  rw [sub_sub_sub_cancel_right,doubled] at ht
  rw [le_div_iff₀ (by positivity)]
  linarith only [ht]

end Cubes.Hat
end FourTerm
