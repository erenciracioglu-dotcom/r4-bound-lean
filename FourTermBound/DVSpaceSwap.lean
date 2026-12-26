module

public import FourTermBound.DVDropTaper

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 240000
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

lemma cont_fixed (e : Vec 32) : Continuous (fun y => h.blend hb hn y e) := by
  have hu : Continuous (fun y => V.solve y e) := by
    apply continuous_pi
    intro i
    simp only [solve,height]
    fun_prop
  have he (y : Vec n) : h.blend hb hn y e = taper b (V.solve y e) := h.formula hb hn _ _
  simp_rw [he]
  exact taper_cont.comp hu

include hd hc hv
lemma change_plane (e : Vec 32) (he : UnitBox e) :
    (∫ y, V.jac * (h.blend hb hn y e * D y) ∂cubeLaw n) =
      ∫ s, taper b s * D (V.image s e) ∂cubeLaw n := by
  let F := fun y => h.blend hb hn y e * D y
  let C := Set.Icc (0:Vec n) 1
  have hm : MeasurableSet C := measurableSet_Icc
  have hu : Continuous (fun y => h.blend hb hn y e) :=
    h.cont_fixed hb hn e
  have hf : Measurable (C.indicator F) := (hu.mul hd).measurable.indicator hm
  have ht : ∀ s, C.indicator F (V.image s e) =
      if UnitBox s then taper b s * D (V.image s e) else 0 := by
    intro s
    split_ifs with hs
    · rw [Set.indicator_of_mem (DR.in_box.mp (hv s e hs he))]
      exact congrArg (fun x => x * D (V.image s e)) (h.taper_on hb hn s e)
    have hz : ¬(h.walls e).valid (V.image s e) := by
      rw [h.valid,V.undo h.nonsingular]
      exact hs
    have hF : F (V.image s e) = 0 := by
      change h.blend hb hn (V.image s e) e * D (V.image s e) = 0
      rw [blend,(h.walls e).ramp_zero hb hn hz,zero_mul]
    simp [Set.indicator,hF]
  have hi := (V.substitute h.nonsingular e (F:=C.indicator F)
    (G:=fun s => taper b s * D (V.image s e)) hf (weighted_int D hd hc V e) ht).value
  rw [integral_const_mul,integral_indicator hm] at hi
  rw [integral_const_mul]
  exact hi

omit hv

lemma density_swap :
    (∫ y, V.jac * h.soft hb hn y * D y ∂cubeLaw n) =
      ∫ e, ∫ y, V.jac * (h.blend hb hn y e * D y) ∂cubeLaw n ∂cubeLaw 32 := by
  have hi : Integrable
      (Function.uncurry (fun y e => V.jac * (h.blend hb hn y e * D y)))
      ((cubeLaw n).prod (cubeLaw 32)) := by
    have ht : Continuous (fun z : Vec n × Vec 32 =>
        V.jac * (h.blend hb hn z.1 z.2 * D z.1)) :=
      continuous_const.mul ((h.blend_joint hb hn).mul (hd.comp continuous_fst))
    apply Integrable.of_bound ht.aestronglyMeasurable V.jac
    filter_upwards with z
    change ‖V.jac * (h.blend hb hn z.1 z.2 * D z.1)‖ ≤ _
    obtain ⟨hl,hu⟩ := ((h.walls z.2).ramp hb hn).cap z.1
    rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg V.jac_nn,blend,abs_of_nonneg hl]
    exact mul_le_of_le_one_right V.jac_nn ((mul_le_of_le_one_right hl (hc _)).trans hu)
  rw [← integral_integral_swap hi]
  simp only [integral_const_mul,integral_mul_const,soft,mul_assoc]

end AtBudget
end Plane
end DS
end FourTerm
