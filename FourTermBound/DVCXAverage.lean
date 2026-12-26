module

public import FourTermBound.DVCXKernel
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {ν : Measure (Vec m)} [IsProbabilityMeasure ν] {P : Vec m → Vec a} {Q : Vec m → Vec b}
    {F : Trial a b} {φ : Vec a → ℝ}

structure Density (φ : Vec a → ℝ) : Prop where
  measurable : Measurable φ
  nonneg : ∀ y, 0 ≤ φ y
  unit : (∫ y, φ y) = 1

lemma Density.finite (h : Density φ) : Integrable φ volume := by
  by_contra he
  exact one_ne_zero (h.unit.symm.trans (integral_undef he))

lemma variable_shift_aux {μ : Measure (Vec a)} [SFinite μ] [μ.IsAddRightInvariant]
    (hf : Integrable φ μ) (hm : Measurable φ) (hφ : ∀ y, 0 ≤ φ y) (hP : Measurable P) :
    Integrable (fun x : Vec a × Vec m => φ (x.1 - P x.2)) (μ.prod ν) := by
  have hc : Measurable (fun x : Vec a × Vec m => φ (x.1 - P x.2)) :=
    hm.comp (measurable_fst.sub (hP.comp measurable_snd))
  apply (integrable_prod_iff' hc.aestronglyMeasurable).mpr
  refine ⟨Filter.Eventually.of_forall fun y => hf.comp_sub_right (P y),?_⟩
  have he : (fun y => ∫ x, ‖φ (x-P y)‖ ∂μ) = (fun _ : Vec m => ∫ x, φ x ∂μ) := by
    funext y
    simp only [Real.norm_eq_abs,abs_of_nonneg (hφ _)]
    exact integral_sub_right_eq_self φ _
  rw [he]
  exact integrable_const _

lemma Density.variable_shift (h : Density φ) (hP : Measurable P) :
    Integrable (fun x : Vec a × Vec m => φ (x.1 - P x.2)) (volume.prod ν) :=
  variable_shift_aux h.finite h.measurable h.nonneg hP

lemma Density.fixed (h : Density φ) :
    Integrable (fun x : Vec a × Vec m => φ x.1) (volume.prod ν) := by
  simpa only [sub_zero] using h.variable_shift (ν:=ν) (P:=fun _ => 0) measurable_const

lemma Density.weighted (h : Density φ) (hP : Measurable P) (hQ : Measurable Q) (hF : Allowed F) :
    Integrable (fun x : Vec a × Vec m => φ (x.1 - P x.2) * F (x.1,Q x.2)) (volume.prod ν) := by
  apply (h.variable_shift hP).mono'
  · exact ((h.measurable.comp (measurable_fst.sub (hP.comp measurable_snd))).mul
      (hF.1.comp (measurable_fst.prodMk (hQ.comp measurable_snd)))).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg _)]
  exact mul_le_of_le_one_right (h.nonneg _) (hF.2 _)

lemma Density.shifted_weighted (h : Density φ) (hP : Measurable P) (hQ : Measurable Q)
    (hF : Allowed F) :
    Integrable (fun x : Vec a × Vec m => φ x.1 * F (x.1+P x.2,Q x.2)) (volume.prod ν) := by
  apply (h.fixed (ν:=ν)).mono'
  · exact ((h.measurable.comp measurable_fst).mul
      (hF.1.comp ((measurable_fst.add (hP.comp measurable_snd)).prodMk
        (hQ.comp measurable_snd)))).aestronglyMeasurable
  refine Filter.Eventually.of_forall fun x => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (h.nonneg _)]
  exact mul_le_of_le_one_right (h.nonneg _) (hF.2 _)

end CX
end FourTerm
