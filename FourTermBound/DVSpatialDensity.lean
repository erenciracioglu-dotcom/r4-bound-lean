module

public import FourTermBound.DVBroadWalls
public import FourTermBound.DVExpected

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
variable (W : Plane n) (y : Vec n)

def inside (e : Vec 32) : ℝ := if UnitBox (W.solve y e) then 1 else 0

def density := W.jac * ∫ e, W.inside y e ∂cubeLaw 32

lemma cont_solve : Continuous (W.solve y) := by
  unfold solve height offset root mat
  apply continuous_pi
  intro i
  simp only [Pi.add_apply]
  fun_prop

lemma indicator_int : Integrable (W.inside y) (cubeLaw 32) := by
  have he : MeasurableSet {e | UnitBox (W.solve y e)} := by
    simp only [DR.in_box]
    exact (W.cont_solve y).measurable measurableSet_Icc
  have hm : Measurable (W.inside y) := Measurable.ite he measurable_const measurable_const
  apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
  apply Eventually.of_forall
  intro e
  unfold inside
  split <;> simp

lemma density_spec :
    Expected (cubeLaw 32) (fun e => W.jac * W.inside y e) (W.density y) :=
  Expected.mul _ (Expected.start (W.indicator_int y))

lemma jac_nn : 0 ≤ W.jac := abs_nonneg _

lemma density_cap : |W.density y| ≤ W.jac := by
  rw [density,abs_mul,abs_of_nonneg W.jac_nn]
  apply mul_le_of_le_one_right W.jac_nn
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C:=1) _).trans
  · simp
  apply Eventually.of_forall
  intro e
  unfold inside
  split <;> simp

end Plane
end DS
end FourTerm
