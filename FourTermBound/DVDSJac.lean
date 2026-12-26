module

public import FourTermBound.DVDSSpatial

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

variable {n p : ℕ}

namespace Plane
variable (V : Plane n)

lemma jac_pos (h : V.A.det ≠ 0) : 0 < V.jac := abs_pos.mpr (inv_ne_zero h)

lemma meas_image (t : Vec 32) : Measurable (fun s => V.image s t) := by
  apply Measurable.of_eval
  intro i
  simp only [image,Pi.add_apply,Matrix.mulVec,dotProduct]
  fun_prop

lemma map_apply (h : V.A.det ≠ 0) (t : Vec 32) :
    Measure.map (fun s => V.image s t) volume = ENNReal.ofReal V.jac • volume := by
  let f := Matrix.toLin' V.A
  have he : LinearMap.det f = V.A.det := LinearMap.det_toLin' V.A
  have hd : LinearMap.det f ≠ 0 := he ▸ h
  have hm := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hd volume
  rw [he] at hm
  have ht : Measurable (fun y : Vec n => V.root t + y) := measurable_const.add measurable_id
  have hv : Measurable f := f.continuous_of_finiteDimensional.measurable
  change Measure.map ((fun y : Vec n => V.root t + y) ∘ f) volume = _
  rw [← Measure.map_map ht hv,hm,Measure.map_smul _ ht.aemeasurable,
      (measurePreserving_add_left volume (V.root t)).map_eq]
  rfl

theorem substitute (h : V.A.det ≠ 0) (t : Vec 32) {F G : Vec n → ℝ}
    (hf : Measurable F) (hg : Integrable G (cubeLaw n))
    (he : ∀ s, F (V.image s t) = if DT.UnitBox s then G s else 0) :
    Expected volume (fun p => V.jac * F p) (∫ s, G s ∂cubeLaw n) := by
  let u := fun s => V.image s t
  have hu : Measurable u := by exact V.meas_image t
  have hu' : F ∘ u = (Set.Icc (0:Vec n) 1).indicator G := by
    funext s
    simp only [Function.comp_apply,u,he,DR.in_box,Set.indicator]
    split_ifs <;> rfl
  have hi : Integrable (F ∘ u) volume := by
    rw [hu',integrable_indicator_iff measurableSet_Icc]
    exact hg
  have hm := (integrable_map_measure hf.aestronglyMeasurable hu.aemeasurable).mpr hi
  have hj : Measure.map u volume = ENNReal.ofReal V.jac • volume := V.map_apply h t
  rw [hj,integrable_smul_measure (ENNReal.ofReal_ne_zero_iff.mpr (V.jac_pos h))
    ENNReal.ofReal_ne_top] at hm
  refine ⟨hm.const_mul _,?_⟩
  have hq := integral_map (μ:=volume) hu.aemeasurable hf.aestronglyMeasurable
  rw [hj,integral_smul_measure,ENNReal.toReal_ofReal (V.jac_pos h).le,smul_eq_mul] at hq
  rw [integral_const_mul,hq]
  change (∫ s, (F ∘ u) s) = _
  rw [hu',integral_indicator measurableSet_Icc]
  rfl

end Plane
end DS
end FourTerm
