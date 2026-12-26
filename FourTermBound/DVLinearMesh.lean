module

public import FourTermBound.DVIntegerFiber
public import FourTermBound.DVHatLine
public import FourTermBound.DVCXTent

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

def blend (p : ℤ → ℝ) (x : ℝ) :=
  (1-(x-⌊x⌋))*p ⌊x⌋ + (x-⌊x⌋)*p (⌊x⌋+1)

lemma blend_pair (p : ℤ → ℝ) (x : ℝ) :
    blend p x = ∑ k ∈ pair x, line k x * p k := by
  have h₁ := Int.floor_le x
  have h₂ := Int.lt_floor_add_one x
  rw [pair,sum_insert (by simp),sum_singleton,line,line,Int.cast_add,Int.cast_one,
    abs_of_nonneg (sub_nonneg.mpr h₁),abs_of_nonpos (sub_nonpos.mpr h₂.le),
    max_eq_right (by linarith),max_eq_right (by linarith),blend]
  ring

lemma blend_finite (hp : ∀ n ∉ s, p n = 0) (x : ℝ) :
    blend p x = ∑ k ∈ s, line k x * p k := by
  rw [blend_pair]
  apply (sum_subset (s₁:=s ∩ pair x) inter_subset_right (f:=fun k => line k x*p k)
    (fun k hk hn => by rw [hp k (fun h => hn (mem_inter.mpr ⟨h,hk⟩)),mul_zero])).symm.trans
  apply sum_subset inter_subset_left
  intro k hk hn
  have ht : line k x = 0 := by
    by_contra h
    exact hn (mem_inter.mpr ⟨hk,covers h⟩)
  rw [ht,zero_mul]

lemma blend_between (hp : Monotone p) (x : ℝ) :
    p ⌊x⌋ ≤ blend p x ∧ blend p x ≤ p (⌊x⌋+1) := by
  have h := sub_nonneg.mpr (hp (show ⌊x⌋ ≤ ⌊x⌋+1 by omega))
  have h₁ := mul_nonneg (sub_nonneg.mpr (Int.floor_le x)) h
  have h₂ := mul_nonneg (sub_nonneg.mpr (Int.lt_floor_add_one x).le) h
  unfold blend
  constructor <;> linarith only [h₁,h₂]

lemma blend_mono (hp : Monotone p) : Monotone (blend p) := by
  intro x y h
  rcases (Int.floor_mono h).eq_or_lt with he|hl
  · unfold blend
    rw [he]
    have h' := sub_nonneg.mpr (hp (show ⌊y⌋ ≤ ⌊y⌋+1 by omega))
    linarith only [mul_nonneg (sub_nonneg.mpr h) h']
  exact (blend_between hp x).2.trans ((hp (by omega : ⌊x⌋+1 ≤ ⌊y⌋)).trans
    (blend_between hp y).1)

lemma blend_shear (p : ℤ → ℝ) (K x : ℝ) :
    blend (fun n => K*(n:ℝ)+p n) x = K*x+blend p x := by
  unfold blend
  push_cast
  ring

lemma blend_neg (p : ℤ → ℝ) (K x : ℝ) :
    blend (fun n => K*(n:ℝ)-p n) x = K*x-blend p x := by
  unfold blend
  push_cast
  ring

lemma blend_lip (hp : ∀ n : ℤ, |p (n+1)-p n| ≤ K) (x y : ℝ) :
    |blend p x-blend p y| ≤ K*|x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm,abs_sub_comm x]
    exact this y x (le_of_not_ge h)
  have h₁ : Monotone (fun n : ℤ => K*(n:ℝ)+p n) := by
    apply monotone_int_of_le_succ
    intro n
    push_cast
    linarith only [(abs_le.mp (hp n)).1]
  have h₂ : Monotone (fun n : ℤ => K*(n:ℝ)-p n) := by
    apply monotone_int_of_le_succ
    intro n
    push_cast
    linarith only [(abs_le.mp (hp n)).2]
  have ht := blend_mono h₁ h
  have hu := blend_mono h₂ h
  rw [blend_shear,blend_shear] at ht
  rw [blend_neg,blend_neg] at hu
  rw [abs_of_nonpos (sub_nonpos.mpr h),abs_le]
  constructor <;> linarith only [ht,hu]

end LinearMesh
end FiberSum
end FourTerm
