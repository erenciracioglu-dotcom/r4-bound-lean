module

public import FourTermBound.DVTaper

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

lemma image_cont (V : Plane n) : Continuous (fun z : Vec n × Vec 32 => V.image z.1 z.2) := by
  apply continuous_pi
  intro i
  simp only [image,root,mat,Pi.add_apply,Matrix.mulVec,dotProduct]
  fun_prop

lemma at_extra (V : Plane n) (e : Vec 32) : Continuous (fun s => V.image s e) := by
  apply continuous_pi
  intro i
  simp only [image,Pi.add_apply,Matrix.mulVec,dotProduct]
  fun_prop

include hd hc
lemma cube_integrable : Integrable D (cubeLaw n) := by
  apply Integrable.of_bound hd.aestronglyMeasurable 1
  filter_upwards with s
  exact (Real.norm_eq_abs _).trans_le (hc s)

lemma times_int (V : Plane n) (e : Vec 32) :
    Integrable (fun s => D (V.image s e)) (cubeLaw n) :=
  cube_integrable (fun s => D (V.image s e)) (hd.comp (at_extra V e))
    (fun s => hc (V.image s e))

lemma weighted_int (V : Plane n) (e : Vec 32) :
    Integrable (fun s => taper b s * D (V.image s e)) (cubeLaw n) := by
  refine cube_integrable (fun s => taper b s * D (V.image s e)) ?_ ?_
  · exact taper_cont.mul (hd.comp (at_extra V e))
  intro s
  rw [abs_mul,abs_of_nonneg (taper_cap _).1]
  exact (mul_le_of_le_one_right (taper_cap _).1 (hc _)).trans (taper_cap _).2

lemma taper_error (V : Plane n) (e : Vec 32) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) :
    |(∫ s, taper b s * D (V.image s e) ∂cubeLaw n) -
      ∫ s, D (V.image s e) ∂cubeLaw n| ≤ exp (-(b^29)) := by
  rw [abs_sub_comm,← integral_sub (times_int D hd hc V e) (weighted_int D hd hc V e),
    ← Real.norm_eq_abs]
  apply le_trans _ (taper_loss hb hn)
  apply norm_integral_le_of_norm_le ((integrable_const _).sub taper_int)
  filter_upwards with s
  rw [Real.norm_eq_abs,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (taper_cap _).2)]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (taper_cap _).2) (hc _)

omit hd hc

namespace AtBudget
variable (h : AtBudget b V) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
  (hv : ∀ s e, UnitBox s → UnitBox e → UnitBox (V.image s e))

lemma taper_on (s : Vec n) (e : Vec 32) :
    h.blend hb hn (V.image s e) e = taper b s := by
  rw [h.formula hb hn,V.undo h.nonsingular]
  rfl

lemma blend_joint : Continuous (fun z : Vec n × Vec 32 => h.blend hb hn z.1 z.2) := by
  have hu : Continuous (fun z : Vec n × Vec 32 => V.solve z.1 z.2) := by
    apply continuous_pi
    intro i
    simp only [solve,height,offset,root,mat,Pi.add_apply]
    fun_prop
  have he (z : Vec n × Vec 32) : h.blend hb hn z.1 z.2 = taper b (V.solve z.1 z.2) :=
    h.formula hb hn _ _
  simp_rw [he]
  exact taper_cont.comp hu

end AtBudget
end Plane
end DS
end FourTerm
