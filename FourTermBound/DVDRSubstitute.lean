module

public import FourTermBound.DVDRJac
public import FourTermBound.DVDRView

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

namespace Plane
variable (A : Plane a) {p q t : Vec a}

theorem substitute (h : A.Good d) (t : Vec a) {F G : Vec a → ℝ}
    (hf : Measurable F) (hg : Integrable G (cubeLaw a))
    (he : ∀ s, F (A.apply s t) = if DT.UnitBox s then G s else 0) :
    Expected volume (fun p => A.jac * F p) (∫ s, G s ∂cubeLaw a) := by
  let u := fun s => A.apply s t
  have hu : Measurable u := by unfold u apply; fun_prop
  have hu' : F ∘ u = (Set.Icc (0:Vec a) 1).indicator G := by
    funext s
    simp only [Function.comp_apply,u,he,in_box,Set.indicator]
    split_ifs <;> rfl
  have hi : Integrable (F ∘ u) volume := by
    rw [hu',integrable_indicator_iff measurableSet_Icc]
    exact hg
  have hm := (integrable_map_measure hf.aestronglyMeasurable hu.aemeasurable).mpr hi
  have hj : Measure.map u volume = ENNReal.ofReal A.jac • volume := A.map_apply h t
  rw [hj,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (A.jac_pos h))
    ENNReal.ofReal_ne_top] at hm
  refine ⟨hm.const_mul _,?_⟩
  have hq := integral_map (μ:=volume) hu.aemeasurable hf.aestronglyMeasurable
  rw [hj,integral_smul_measure,ENNReal.toReal_ofReal A.jac_nonneg,smul_eq_mul] at hq
  rw [integral_const_mul,hq]
  change (∫ s, (F ∘ u) s) = _
  rw [hu',integral_indicator measurableSet_Icc]
  rfl

end Plane
end DR
end FourTerm
