module

public import FourTermBound.DVCXShift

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

variable {ν : Measure (Vec m)} [IsProbabilityMeasure ν] {P : Vec m → Vec a}
    {K : Vec a → Measure (Vec m)} {Q : Vec m → Vec b} {F : Trial a b} {s ε : ℝ}

open Smoothing

lemma shape_measurable (s : ℝ) : Measurable (shape (d:=a) s) := by
  have h (i : Fin a) : Continuous (fun y : Vec a => tent s (y i)) :=
    (continuous_tent s).comp' (continuous_apply (A:=fun _ : Fin a => ℝ) i)
  exact (continuous_finsetProd (f:=fun (i : Fin a) (y : Vec a) => tent s (y i))
    univ (fun i _ => h i)).measurable

omit [IsProbabilityMeasure ν] in
lemma Disintegrates.tent (hK : Disintegrates ν P K) (hs : 0 < s) (y : Vec a) :
    Expected volume (fun x => tentKernel s (y-x) * (K x).real Set.univ)
      (∫ z, tentKernel s (y-P z) ∂ν) := by
  have hm := (shape_measurable s).comp (measurable_const (a:=y) |>.sub hK.measurable)
  have h := hK.split (fun z => shape s (y-P z)) hm (fun z => by
    rw [abs_of_nonneg (shape_range hs _).1]; exact (shape_range hs _).2)
  have he (x : Vec a) :
      (∫ z, shape s (y-P z) ∂K x) = shape s (y-x)*(K x).real Set.univ := by
    have hh : (∫ z, shape s (y-P z) ∂K x) = ∫ _z, shape s (y-x) ∂K x :=
      integral_congr_ae ((hK.on_output x).mono fun z hz => by simp only [hz])
    rw [hh,integral_const,smul_eq_mul,mul_comm]
  simp_rw [he] at h
  unfold tentKernel
  rw [integral_const_mul]
  simp_rw [mul_assoc]
  exact Expected.mul _ h

lemma tentKernel_symm (s : ℝ) (x y : Vec a) : tentKernel s (x-y) = tentKernel s (y-x) := by
  simp only [tentKernel,shape,tent,Pi.sub_apply]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [abs_sub_comm]

omit [IsProbabilityMeasure ν] in
lemma Disintegrates.density (hK : Disintegrates ν P K) (hs : 0 < s)
    (hm : ∀ x, (K x).real Set.univ ≤ C) (y : Vec a) :
    (∫ z, tentKernel s (y-P z) ∂ν) ≤ C := by
  have h := hK.tent hs y
  have hd : Density (tentKernel (a:=a) s) := tent_density hs
  have h₁ := integral_mono h.finite ((hd.finite.comp_sub_right y).mul_const C)
    (fun x => by
      change tentKernel s (y-x) * _ ≤ tentKernel s (x-y) * C
      rw [tentKernel_symm s y]
      exact mul_le_mul_of_nonneg_left (hm x) (hd.nonneg _))
  rwa [h.value,integral_mul_const,integral_sub_right_eq_self,hd.unit,one_mul] at h₁

lemma Disintegrates.smooth_cap (hK : Disintegrates ν P K) (hs : 0 < s)
    (hm : ∀ x, (K x).real Set.univ ≤ C) (hF : Allowed F) (Q : Vec m → Vec b) (y : Vec a) :
    |smoothTrial ν P Q s F y| ≤ C := by
  have hi : Integrable (fun z => tentKernel s (y-P z)) ν := by
    apply (integrable_const (μ:=ν) ((s⁻¹)^a)).mono'
    · exact ((kernel_continuous s).measurable.comp
        ((measurable_const (a:=y)).sub hK.measurable)).aestronglyMeasurable
    apply Filter.Eventually.of_forall
    intro z
    rw [Real.norm_eq_abs,abs_of_nonneg (tentKernel_nonneg hs _),tentKernel]
    exact mul_le_of_le_one_right (by positivity) (shape_range hs _).2
  rw [smoothTrial,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply le_trans _ (hK.density hs hm y)
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hi
  apply Filter.Eventually.of_forall
  intro z
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (tentKernel_nonneg hs _)]
  exact mul_le_of_le_one_right (tentKernel_nonneg hs _) (hF.2 _)

end CX
end FourTerm
