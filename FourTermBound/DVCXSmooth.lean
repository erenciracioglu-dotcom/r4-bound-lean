module

public import FourTermBound.DVCXAverage
public import FourTermBound.DVCXTent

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

lemma tent_density (hs : 0 < s) : Density (tentKernel (a:=a) s) :=
  ⟨(kernel_continuous s).measurable,tentKernel_nonneg hs,expected_tent hs⟩

def evaluate (ν : Measure (Vec m)) (P : Vec m → Vec a) (Q : Vec m → Vec b)
    (F : Trial a b) (v : Vec a) := ∫ z, F (v+P z,Q z) ∂ν

lemma shift_rule (g : Vec a → ℝ) (u : Vec a) (φ : Vec a → ℝ) :
    (∫ y, φ (y-u)*g y) = ∫ v, φ v * g (v+u) := by
  have h := integral_add_right_eq_self (μ:=volume) (fun y => φ (y-u)*g y) u
  simpa only [add_sub_cancel_right] using h.symm

theorem smooth_expected (hs : 0 < s) (hP : Measurable P) (hQ : Measurable Q) (hF : Allowed F) :
    Expected volume (smoothTrial ν P Q s F)
      (∫ v, tentKernel s v * evaluate ν P Q F v) := by
  have hd : Density (tentKernel (a:=a) s) := tent_density hs
  have hw := hd.weighted (ν:=ν) hP hQ hF
  have ht := hd.shifted_weighted (ν:=ν) hP hQ hF
  refine ⟨hw.integral_prod_left,?_⟩
  unfold smoothTrial evaluate
  simp_rw [← MeasureTheory.integral_const_mul]
  rw [integral_integral_swap (f:=fun y z => tentKernel s (y-P z)*F (y,Q z)) hw,
    integral_integral_swap (f:=fun v z => tentKernel s v*F (v+P z,Q z)) ht]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z =>
    shift_rule (fun y => F (y,Q z)) (P z) (tentKernel s))

lemma shifted_integrable (hs : 0 < s) (hP : Measurable P) (hQ : Measurable Q) (hF : Allowed F) :
    Integrable (fun v => tentKernel s v * evaluate ν P Q F v) volume := by
  have hd : Density (tentKernel (a:=a) s) := tent_density hs
  have ht := hd.shifted_weighted (ν:=ν) hP hQ hF
  unfold evaluate
  simp_rw [← MeasureTheory.integral_const_mul]
  exact ht.integral_prod_left

end CX
end FourTerm
