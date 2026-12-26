module

public import FourTermBound.DVStretch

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


theorem change_units (hD : ∀ i, 0 < D i) {H : (β → ℝ) → ℝ} (hc : Continuous H) :
    (∫ t, H (unitize D t) / ∏ i, D i) = ∫ t, H t := by
  let m := diagonal fun i => (D i)⁻¹
  have hm : m.det = (∏ i, D i)⁻¹ := by unfold m; rw [det_diagonal,prod_inv_distrib]
  have hp : 0 < ∏ i, D i := prod_pos fun i _ => hD i
  have he (t) : unitize D t = m.mulVec t := by
    funext i
    simp [m,unitize,mulVec_diagonal,div_eq_mul_inv,mul_comm]
  simp_rw [he]
  rw [integral_div,change_linear (M:=m) (by rw [hm]; positivity) hc,hm,
    abs_of_pos (inv_pos.mpr hp),inv_inv,mul_div_cancel_left₀ _ hp.ne']

theorem rescaled_value (hA : A.det ≠ 0) (B : Matrix α β ℤ)
    (hE : ∀ i, 0 < E i) (hD : ∀ i, 0 < D i) (hf : Shape f a) (hg : Shape g a)
    (y : α → ℝ) :
    value A B (fun v t => density (adjust E f) v * density (adjust D g) t) y =
      output (rescale A E 1) (rescale B D 1) f g y := by
  have hc : Continuous (integrand (rescale A E 1) (rescale B D 1) f g y) :=
    hg.prod_cont.mul (kernel_cont hf _ _ _)
  rw [value,← integral_const_mul,output,← change_units hD hc]
  apply integral_congr_ae
  filter_upwards with t
  simp only [plane,integrand,kernel,shaped,solved hA _ hE hD,determinant _ hE,
    div_eq_mul_inv,_root_.mul_inv_rev]
  ring

end Stretch
end FiberSum
end FourTerm
