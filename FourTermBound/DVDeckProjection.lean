module

public import FourTermBound.DVDeckContinuous
public import FourTermBound.DVDeckTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

variable {f : (α → ℝ) → (β → ℝ) → ℝ} {g : (α → ℝ) → ℝ}

lemma value_nonneg (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hn : ∀ v t, 0 ≤ f v t) (y : α → ℝ) :
    0 ≤ value A B f y :=
  mul_nonneg (by positivity) (integral_nonneg fun t => hn _ t)

theorem value_compact (hA : A.det ≠ 0) (B : Matrix α β ℤ)
    (hk : HasCompactSupport (Function.uncurry f)) :
    HasCompactSupport (value A B f) := by
  apply HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image (out_cont A B))
  intro y hy
  by_contra h
  have he : plane A B f y = 0 := by
    funext t
    by_contra hh
    apply h
    refine ⟨(solve (real A) (real B) y t,t),subset_tsupport _ hh,?_⟩
    change mapOut A B (solve (real A) (real B) y t) t = y
    rw [mapOut,solve,mulVec_mulVec,mul_nonsing_inv _ (invertible hA),one_mulVec,sub_add_cancel]
  apply hy
  simp [value,he]

end Cover
end FiberSum

end FourTerm
