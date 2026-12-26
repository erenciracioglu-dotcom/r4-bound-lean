module

public import FourTermBound.DVContinuousWall
public import FourTermBound.DVWallGrid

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
variable {I : Box} {V : Plane I.n}


open Filter
open Smoothing
namespace AtBudget
variable (h : AtBudget b V) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b)


lemma discrepancy (y : Vec I.n) (e : Vec 32) :
    |V.inside y e - h.blend hb hn y e| ≤
    ∑ j, Strip.mask b ((h.walls e).row j) ((h.walls e).c j) y := by
  let W := h.walls e
  have hpos (j : Fin W.h) (_ : j ∈ univ) :
      0 ≤ Strip.mask b (W.row j) (W.c j) y := (Strip.cap _ _ _ _).1
  rw [inside,← h.valid,blend]
  by_cases hv : W.valid y
  · rw [ite_eq_left hv]
    by_cases he : W.edge y
    · obtain ⟨j,hj⟩ := he
      apply le_trans _ (single_le_sum hpos (mem_univ j))
      rw [Strip.major hj]
      have ht := (W.ramp hb hn).cap y
      rw [abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact sub_le_self _ ht.1
    rw [W.ramp_one hb hn hv he,sub_self,abs_zero]
    exact sum_nonneg hpos
  rw [ite_eq_right hv,W.ramp_zero hb hn hv,sub_self,abs_zero]
  exact sum_nonneg hpos

def distance (h : AtBudget b V) (hb : 100 ≤ b) (hn : (I.n:ℝ) ≤ b) (i : Pt I.n) (e : Vec 32) :=
  |V.inside (normalized I i) e - h.blend hb hn (normalized I i) e|

lemma distance_int (i : Pt I.n) :
    Integrable (h.distance hb hn i) (cubeLaw 32) :=
  ((V.indicator_int _).sub (h.blend_int hb hn _)).abs

lemma distance_estimate (i : Pt I.n) :
    |V.density (normalized I i) - V.jac*h.soft hb hn (normalized I i)| ≤
      V.jac*(∫ e, h.distance hb hn i e ∂cubeLaw 32) := by
  rw [density,soft,← mul_sub,abs_mul,abs_of_nonneg V.jac_nn,
    ← integral_sub (V.indicator_int _) (h.blend_int hb hn _)]
  apply mul_le_mul_of_nonneg_left _ V.jac_nn
  simp only [distance,← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm _

lemma soft_close (he : ∀ j, exp (b^30) ≤ I.H j) :
    avg I.sites (fun i => |V.density (normalized I i) -
      V.jac*h.soft hb hn (normalized I i)|) ≤ V.jac*exp (-(b^29)) := by
  apply (avg.mono (fun i _ => h.distance_estimate hb hn i)).trans
  rw [avg.mul]
  apply mul_le_mul_of_nonneg_left _ V.jac_nn
  have H := Expected.mean I.sites (fun i _ => Expected.start (h.distance_int hb hn i))
  rw [← H.value]
  apply (integral_mono H.finite (integrable_const (exp (-(b^29)))) ?_).trans
  · simp
  intro e
  exact (avg.mono (fun i _ => h.discrepancy hb hn (normalized I i) e)).trans
    (Strip.total hb hn he (h.walls e))

end AtBudget
end Plane
end DS
end FourTerm
