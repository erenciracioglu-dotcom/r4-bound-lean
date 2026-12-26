module

public import FourTermBound.DVFiberPush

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

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

variable {H : (α → ℝ) → ℝ}

/-- The density appearing in the estimate integrates all continuous
tests against the image of the original product law. -/
theorem Minor.push (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hH : Continuous H) :
    (∫ y, output M N f g y * H y) =
      ∫ t, density g t * ∫ v, density f v * H (M.mulVec v+N.mulVec t) := by
  simp only [output,← integral_mul_const]
  have he := integral_integral_swap (f:=fun y t => integrand M N f g y t * H y)
    (joint_int h hf hg hH)
  apply he.trans
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro t
  simp only [integrand,mul_assoc,integral_const_mul,h.push_fixed hf hH]

lemma output_nonneg (hf : Shape f a) (hg : Shape g a) (y : α → ℝ) :
    0 ≤ output M N f g y := by
  apply integral_nonneg
  intro t
  exact mul_nonneg (prod_nonneg fun i _ => hg.nonneg i _)
    (div_nonneg (prod_nonneg fun i _ => hf.nonneg i _) (abs_nonneg _))

lemma Minor.total (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hn : Normalized f) (hp : Normalized g) : (∫ y, output M N f g y) = 1 := by
  simpa only [mul_one,hn.total,hp.total] using
    h.push (N:=N) hf hg (continuous_const (y:=(1:ℝ)))

end FiberSum

end FourTerm
