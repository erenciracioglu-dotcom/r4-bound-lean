module

public import FourTermBound.DVDeckProjection
public import FourTermBound.DVIntegerFiber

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

open MeasureTheory Cover
namespace Stretch

def unitize (D : β → ℝ) (x : β → ℝ) (i : β) := x i / D i
def applyAt (D : β → ℝ) (x : β → ℝ) (i : β) := D i * x i
def adjust (D : β → ℝ) (g : β → ℝ → ℝ) (i : β) (x : ℝ) := g i (x/D i)/D i

omit [Fintype β] in
lemma recover (hD : ∀ i, 0 < D i) (x : β → ℝ) : applyAt D (unitize D x) = x := by
  funext i
  exact mul_div_cancel₀ _ (hD i).ne'

lemma shaped (D : β → ℝ) (g : β → ℝ → ℝ) (x : β → ℝ) :
    density (adjust D g) x = density g (unitize D x) / ∏ i, D i := by
  unfold density adjust unitize
  rw [Finset.prod_div_distrib]

lemma nn (hD : ∀ i, 0 < D i) (hg : Shape g a) (x : β → ℝ) :
    0 ≤ density (adjust D g) x :=
  prod_nonneg fun i _ => div_nonneg (hg.nonneg _ _) (hD i).le

lemma cont (D : β → ℝ) (hg : Shape g a) : Continuous (density (adjust D g)) := by
  have hc : Continuous (unitize D) := by unfold unitize; fun_prop
  simp_rw [show density (adjust D g) = fun x => density g (unitize D x) / ∏ i, D i from
    funext (shaped D g)]
  exact (hg.prod_cont.comp hc).div_const _

lemma compact (hD : ∀ i, 0 < D i) (hg : Shape g a) : HasCompactSupport (density (adjust D g)) := by
  have hc : Continuous (applyAt D) := by unfold applyAt; fun_prop
  apply HasCompactSupport.of_support_subset_isCompact (hg.compact.isCompact.image hc)
  intro x hx
  refine ⟨unitize D x,subset_tsupport _ ?_,recover hD x⟩
  intro h
  exact hx (by rw [shaped,show density g (unitize D x) = 0 from h,zero_div])

omit [Fintype α] [DecidableEq α] in
lemma eval (B : Matrix α β ℤ) (hD : ∀ i, 0 < D i) (x : β → ℝ) :
    (rescale B D 1).mulVec (unitize D x) = (real B).mulVec x := by
  funext i
  simp only [real,rescale,of_apply,map_apply,mulVec,dotProduct,unitize,div_one,mul_assoc]
  exact sum_congr rfl fun k _ => congrArg (_ * ·) (mul_div_cancel₀ _ (hD k).ne')

lemma determinant (A : Matrix α α ℤ) (hE : ∀ i, 0 < E i) :
    |(rescale A E 1).det| = (A.det.natAbs:ℝ) * ∏ i, E i := by
  rw [rescale_det,one_pow,div_one,abs_mul,abs_of_pos (prod_pos fun i _ => hE i),
    ← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma solved (hA : A.det ≠ 0) (B : Matrix α β ℤ) (hE : ∀ i, 0 < E i) (hD : ∀ i, 0 < D i)
    (y : α → ℝ) (t : β → ℝ) :
    solve (rescale A E 1) (rescale B D 1) y (unitize D t) =
      unitize E (solve (real A) (real B) y t) := by
  have hm : IsUnit (rescale A E 1).det := by
    rw [isUnit_iff_ne_zero,← abs_pos,determinant _ hE]
    exact mul_pos (by exact_mod_cast Int.natAbs_pos.mpr hA) (prod_pos fun i _ => hE i)
  rw [solve,eval _ hD,← show (rescale A E 1).mulVec (unitize E (solve (real A) (real B) y t)) =
    y - (real B).mulVec t by rw [eval _ hE,solve,mulVec_mulVec,
      mul_nonsing_inv _ (invertible hA),one_mulVec],
    mulVec_mulVec,nonsing_inv_mul _ hm,one_mulVec]

end Stretch
end FiberSum
end FourTerm
