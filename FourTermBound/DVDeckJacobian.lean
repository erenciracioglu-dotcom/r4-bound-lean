module

public import FourTermBound.DVDeckKernel
public import Mathlib.MeasureTheory.Group.Integral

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

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

variable {H : (α → ℝ) → ℝ≥0∞}

omit [Fintype β] in
lemma change {M : Matrix α α ℝ} (hM : M.det ≠ 0) (hH : Measurable H) :
    (∫⁻ v, H (M.mulVec v)) = (ENNReal.ofReal |M.det|)⁻¹ * ∫⁻ v, H v := by
  have hc : Continuous (Matrix.toLin' M) :=
    continuous_const.matrix_mulVec continuous_id
  have hi := lintegral_map (μ:=volume) hH hc.measurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM,lintegral_smul_measure,
    abs_inv,ENNReal.ofReal_inv_of_pos (abs_pos.mpr hM),smul_eq_mul] at hi
  exact hi.symm

omit [Fintype β] in
lemma jacobian (A : Matrix α α ℤ) :
    ENNReal.ofReal |(real A).det| = A.det.natAbs := by
  rw [real,← Int.cast_det,← ENNReal.ofReal_natCast]
  congr 1
  rw [← Int.cast_abs]
  rw [← Int.natCast_natAbs,Int.cast_natCast]

lemma section_joint (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry (sectionAt A B F)) := by
  have hc : Continuous (fun p : (α → ℝ) × (β → ℝ) => solve (real A) (real B) p.1 p.2) :=
    continuous_const.matrix_mulVec (continuous_fst.sub (continuous_const.matrix_mulVec continuous_snd))
  exact hF.comp (hc.measurable.prodMk measurable_snd)

lemma pushed_meas (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) : Measurable (pushed A B F) :=
  measurable_const.mul (section_joint A B hF).lintegral_prod_right

lemma test_fixed (hA : A.det ≠ 0) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) (hH : Measurable H) (t : β → ℝ) :
    (∫⁻ v, F v t * H (mapOut A B v t)) =
    (A.det.natAbs:ℝ≥0∞)⁻¹ * ∫⁻ y, sectionAt A B F y t * H y := by
  let G := fun y => sectionAt A B F y t * H y
  have hm : Measurable G := ((section_joint _ _ hF).comp
    (measurable_id.prodMk measurable_const)).mul hH
  change _ = _ * ∫⁻ y, G y
  rw [← jacobian,← lintegral_add_right_eq_self G ((real B).mulVec t),
    ← change (M:=real A) (isUnit_iff_ne_zero.mp (invertible hA))
      (H:=fun v => G (v+(real B).mulVec t)) (hm.comp (measurable_id.add measurable_const))]
  simp only [G,sectionAt,mapOut,solve,add_sub_cancel_right,mulVec_mulVec,
    nonsing_inv_mul _ (invertible hA),one_mulVec]

end Cover
end FiberSum
end FourTerm
