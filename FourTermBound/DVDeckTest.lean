module

public import FourTermBound.DVDeckJacobian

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

omit [DecidableEq α] in
lemma out_cont (A : Matrix α α ℤ) (B : Matrix α β ℤ) :
    Continuous (Function.uncurry (mapOut A B)) :=
  (continuous_const.matrix_mulVec continuous_fst).add
    (continuous_const.matrix_mulVec continuous_snd)

theorem test (hA : A.det ≠ 0) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) (hH : Measurable H) :
    (∫⁻ y, pushed A B F y * H y) =
      ∫⁻ q : (α → ℝ) × (β → ℝ), F q.1 q.2 * H (mapOut A B q.1 q.2) := by
  let K := fun (y : α → ℝ) (t : β → ℝ) => sectionAt A B F y t * H y
  have hk : Measurable (Function.uncurry K) :=
    (section_joint _ _ hF).mul (hH.comp measurable_fst)
  have he (y) : pushed A B F y * H y =
      (A.det.natAbs:ℝ≥0∞)⁻¹ * ∫⁻ t, K y t := by
    unfold K pushed integral
    rw [lintegral_mul_const _ (section_meas _ _ hF y),mul_assoc]
  have hj := hF.mul (hH.comp (out_cont A B).measurable)
  simp_rw [he]
  rw [lintegral_const_mul _ hk.lintegral_prod_right,lintegral_lintegral_swap hk.aemeasurable,
    ← lintegral_const_mul _ hk.lintegral_prod_left]
  refine Eq.trans ?_ (lintegral_prod_symm (μ:=volume) (ν:=volume) _ hj.aemeasurable).symm
  exact lintegral_congr (fun t => (test_fixed hA B hF hH t).symm)

end Cover
end FiberSum
end FourTerm
