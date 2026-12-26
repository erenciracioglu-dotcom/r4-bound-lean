module

public import FourTermBound.DVSpatialDensity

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
namespace AtBudget
variable (h : AtBudget b V) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)


def blend (h : AtBudget b V) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
    (y : Vec n) (e : Vec 32) := ((h.walls e).ramp hb hn).val y

lemma formula (y : Vec n) (e : Vec 32) :
    h.blend hb hn y e =
      (∏ i, clip (exp (b^30)*V.solve y e i)) *
      (∏ i, clip (exp (b^30)*(1-V.solve y e i))) := by
  change (∏ i : Fin (n+n), (h.walls e).step i y) = _
  rw [Fin.prod_univ_add]
  simp only [Walls.step,walls,Fin.append_left,Fin.append_right,upper_wall,solve]

lemma continuous (y : Vec n) : Continuous (h.blend hb hn y) := by
  simp_rw [show h.blend hb hn y = _ from funext (h.formula hb hn y)]
  have hc := V.cont_solve y
  unfold clip
  fun_prop

lemma blend_int (y : Vec n) : Integrable (h.blend hb hn y) (cubeLaw 32) := by
  apply (integrable_const (1:ℝ)).mono' (h.continuous hb hn y).measurable.aestronglyMeasurable
  apply Eventually.of_forall
  intro e
  have hp := ((h.walls e).ramp hb hn).cap y
  rw [Real.norm_eq_abs,blend,abs_of_nonneg hp.1]
  exact hp.2

def soft (h : AtBudget b V) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) (y : Vec n) :=
  ∫ e, h.blend hb hn y e ∂cubeLaw 32

lemma soft_cap (y : Vec n) : 0 ≤ h.soft hb hn y ∧ h.soft hb hn y ≤ 1 := by
  refine ⟨integral_nonneg (fun e => (((h.walls e).ramp hb hn).cap y).1),?_⟩
  apply (integral_mono (h.blend_int hb hn y) (integrable_const (1:ℝ))
    (fun e => (((h.walls e).ramp hb hn).cap y).2)).trans
  simp

lemma soft_lip : Lip (h.soft hb hn) (exp (b^32)) := by
  intro y z s hs he
  rw [soft,soft,← integral_sub (h.blend_int hb hn y) (h.blend_int hb hn z),← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=exp (b^32)*s) _).trans
  · simp
  apply Eventually.of_forall
  intro e
  rw [Real.norm_eq_abs]
  exact ((h.walls e).ramp hb hn).lip y z s hs he

end AtBudget
end Plane
end DS
end FourTerm
