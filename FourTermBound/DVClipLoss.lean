module

public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

/-- Truncate the residual so that each new correlation is against
a bounded function, as needed for comparison of the two boxes. -/
def clip (M x : ℝ) := max (-M) (min x M)

def loss (M x : ℝ) := 2*x*clip M x - clip M x ^ 2

lemma clip_bound (hm : 0 ≤ M) (x : ℝ) : |clip M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩

lemma clip_lo {x : ℝ} (hx : x ≤ -M) : clip M x = -M :=
  max_eq_left ((min_le_left _ _).trans hx)

lemma clip_hi (hm : 0 ≤ M) {x : ℝ} (hx : M ≤ x) : clip M x = M := by
  rw [clip,min_eq_right hx,max_eq_right (by linarith)]

lemma clip_fix {x : ℝ} (hx : |x| ≤ M) : clip M x = x := by
  rw [clip,min_eq_left (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

lemma tight (hm : 0 ≤ M) (x : ℝ) :
    (x-clip M x)*clip M x = M*|x-clip M x| := by
  by_cases hl : x ≤ -M
  · rw [clip_lo hl,abs_of_nonpos (sub_nonpos.mpr hl)]
    ring
  by_cases hu : M ≤ x
  · rw [clip_hi hm hu,abs_of_nonneg (sub_nonneg.mpr hu),mul_comm]
  rw [clip_fix (abs_le.mpr ⟨(lt_of_not_ge hl).le,(lt_of_not_ge hu).le⟩)]
  simp

lemma loss_lower (hm : 0 ≤ M) (x : ℝ) : 2*M*|x-clip M x| ≤ loss M x := by
  unfold loss
  linarith only [tight hm x,sq_nonneg (clip M x)]

lemma loss_nonneg (hm : 0 ≤ M) (x : ℝ) : 0 ≤ loss M x :=
  le_trans (by positivity) (loss_lower hm x)

lemma loss_le (M x : ℝ) : loss M x ≤ x^2 := by
  unfold loss
  linarith only [sq_nonneg (x-clip M x)]

lemma decrease (hm : 0 ≤ M) (x y : ℝ) :
    loss M (x-y) ≤ loss M x - 2*y*clip M x + y^2 := by
  have h : (x-clip M x)*clip M (x-y) ≤ M*|x-clip M x| := by
    apply (le_abs_self _).trans
    rw [abs_mul,mul_comm M]
    exact mul_le_mul_of_nonneg_left (clip_bound hm _) (abs_nonneg _)
  unfold loss
  linarith only [h,tight hm x,sq_nonneg (clip M (x-y)-clip M x+y)]

end DP
end FourTerm
