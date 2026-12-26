module

public import FourTermBound.DVDRPlane
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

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

lemma solve_apply (h : A.Good d) (s t : Vec a) : A.solve (A.apply s t) t = s := by
  ext i
  simp only [solve,apply]
  rw [show A.c i + A.second i*t i + A.slope i*s i - A.c i - A.second i*t i =
    A.slope i*s i by ring,mul_div_cancel_left₀ _ (h.primary i)]

lemma jac_pos (h : A.Good d) : 0 < A.jac :=
  Finset.prod_pos fun i _ => inv_pos.mpr (abs_pos.mpr (h.primary i))

lemma map_diag (h : A.Good d) :
    Measure.map (fun s : Vec a => fun i => A.slope i*s i) volume =
      ENNReal.ofReal A.jac • volume := by
  let D := Matrix.toLin' (Matrix.diagonal A.slope)
  have he : LinearMap.det D = ∏ i, A.slope i := by
    rw [show D = _ from rfl,LinearMap.det_toLin',Matrix.det_diagonal]
  have hd : LinearMap.det D ≠ 0 := he ▸ prod_ne_zero_iff.mpr (fun i _ => h.primary i)
  have hj : |(LinearMap.det D)⁻¹| = A.jac := by rw [he,abs_inv,Finset.abs_prod,jac,prod_inv_distrib]
  have hm := Measure.map_linearMap_addHaar_pi_eq_smul_addHaar hd volume
  rw [hj] at hm
  have hv : (fun s : Vec a => fun i => A.slope i*s i) = ⇑D := by
    ext s i
    symm
    exact Matrix.mulVec_diagonal A.slope s i
  rw [hv]
  exact hm

lemma map_apply (h : A.Good d) (t : Vec a) :
    Measure.map (fun s => A.apply s t) volume = ENNReal.ofReal A.jac • volume := by
  let c : Vec a := fun i => A.c i + A.second i*t i
  let f (s : Vec a) : Vec a := fun i => A.slope i*s i
  have ht : Measurable (fun p => c+p) := measurable_const.add measurable_id
  have hv : Measurable f := by unfold f; fun_prop
  change Measure.map ((fun p => c+p) ∘ f) volume = _
  rw [← Measure.map_map ht hv,show Measure.map f volume = _ from A.map_diag h,
    Measure.map_smul _ ht.aemeasurable,(measurePreserving_add_left volume c).map_eq]

end Plane
end DR
end FourTerm
