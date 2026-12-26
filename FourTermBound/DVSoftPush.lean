module

public import FourTermBound.DVSpaceSwap

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {n : ℕ} {b : ℝ}

namespace Plane
variable {V : Plane n}


open Filter
open Smoothing

variable (D : Vec n → ℝ) (hd : Continuous D) (hc : ∀ s, |D s| ≤ 1)


namespace AtBudget
variable (h : AtBudget b V) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
  (hv : ∀ s e, UnitBox s → UnitBox e → UnitBox (V.image s e))


include hd hc
lemma global_int (V : Plane n) {g : Vec n → ℝ} (hc' : Continuous g) (hg : ∀ s, |g s| ≤ 1) :
    Integrable (fun e => ∫ s, g s * D (V.image s e) ∂cubeLaw n) (cubeLaw 32) := by
  have hi : Integrable (fun z : Vec n × Vec 32 => g z.1 * D (V.image z.1 z.2))
      ((cubeLaw n).prod (cubeLaw 32)) := by
    have ht : Continuous (fun z : Vec n × Vec 32 => g z.1 * D (V.image z.1 z.2)) :=
      (hc'.comp continuous_fst).mul (hd.comp (image_cont V))
    apply Integrable.of_bound ht.aestronglyMeasurable 1
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hc _)).trans (hg _)
  exact hi.integral_prod_right

include hv in
theorem soft_push :
    |(∫ y, V.jac * h.soft hb hn y * D y ∂cubeLaw n) -
      ∫ e, ∫ s, D (V.image s e) ∂cubeLaw n ∂cubeLaw 32| ≤ exp (-(b^29)) := by
  have he : (∫ y, V.jac * h.soft hb hn y * D y ∂cubeLaw n) =
      ∫ e, ∫ s, taper b s * D (V.image s e) ∂cubeLaw n ∂cubeLaw 32 := by
    rw [density_swap D hd hc h hb hn]
    apply integral_congr_ae
    filter_upwards [DR.ae_box] with e he
    exact change_plane D hd hc h hb hn hv e he
  have hi := global_int D hd hc V (g:=fun _ => 1) continuous_const (by simp)
  simp only [one_mul] at hi
  have hj := global_int D hd hc V (g:=taper b) taper_cont fun s => by
    rw [abs_of_nonneg (taper_cap _).1]
    exact (taper_cap _).2
  rw [he,← integral_sub hj hi,← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=exp (-(b^29))) _).trans
  · simp
  filter_upwards with e
  rw [Real.norm_eq_abs]
  exact taper_error D hd hc V e hb hn

end AtBudget
end Plane
end DS
end FourTerm
