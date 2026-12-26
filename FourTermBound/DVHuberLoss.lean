module

public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Huber
variable {R x y z : ℝ}

def clip (R x : ℝ) := max (-R) (min x R)

def loss (R x : ℝ) := (clip R x)^2 + 2*R*|x-clip R x|

lemma cap (h : 0 ≤ R) (x : ℝ) : |clip R x| ≤ R :=
  abs_le.mpr ⟨le_max_left _ _,max_le (by linarith only [h]) (min_le_right _ _)⟩

lemma positive (h : 0 ≤ R) (x : ℝ) : 0 ≤ loss R x := by
  unfold loss
  positivity

lemma dual (h : 0 ≤ R) (x : ℝ) :
    loss R x = 2*clip R x*x - (clip R x)^2 := by
  unfold loss clip
  rcases le_total x R with hx|hx
  · rw [min_eq_left hx]
    rcases le_total x (-R) with hu|hu
    · rw [max_eq_left hu,abs_of_nonpos (sub_nonpos.mpr hu)]
      ring
    rw [max_eq_right hu,sub_self,abs_zero]
    ring
  rw [min_eq_right hx,max_eq_right (by linarith only [h] : -R ≤ R),
    abs_of_nonneg (sub_nonneg.mpr hx)]
  ring

lemma upper (h : 0 ≤ R) (x z : ℝ) :
    loss R x ≤ (x-z)^2 + 2*R*|z| := by
  have hh := (le_abs_self (clip R x * z)).trans
    (show |clip R x * z| ≤ R*|z| by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (cap h x) (abs_nonneg _))
  rw [dual h]
  nlinarith only [hh,sq_nonneg (x-z-clip R x)]

lemma start (h : 0 ≤ R) (hx : |x| ≤ 1) : loss R x ≤ 1 := by
  have he := upper h x 0
  rw [sub_zero,abs_zero,mul_zero,add_zero,← sq_abs] at he
  exact he.trans (pow_le_one₀ (abs_nonneg _) hx)

lemma move (h : 0 ≤ R) (x y : ℝ) :
    loss R (x-y) ≤ loss R x - 2*clip R x*y + y^2 := by
  apply (upper h _ (x-clip R x)).trans
  unfold loss
  exact le_of_eq (by ring)

lemma tail (h : 0 ≤ R) (x : ℝ) : R * |x-clip R x| ≤ loss R x := by
  unfold loss
  linarith only [sq_nonneg (clip R x),mul_nonneg h (abs_nonneg (x-clip R x))]

end DG.Huber
end FourTerm
