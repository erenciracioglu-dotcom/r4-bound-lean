module

public import FourTermBound.DVDRChosen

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

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

structure Family (V : Vec m → View a m) : Prop where
  offset : Measurable fun x => (V x).A.c
  slope : Measurable fun x => (V x).A.slope
  second : Measurable fun x => (V x).A.second
  joint : Measurable fun w : Vec m × Vec a × Vec a => (V w.1).join w.2.1 w.2.2

namespace Family
variable (h : Family V) {g : Vec m → ℝ}
include h

lemma jac : Measurable (fun x => (V x).A.jac) := by
  simp only [Plane.jac,← Real.norm_eq_abs]
  apply Finset.measurable_prod
  intro i _
  exact ((measurable_pi_apply i).comp h.slope).norm.inv

lemma solve : Measurable (fun w : (Vec m × Vec a) × Vec a =>
    (V w.1.1).A.solve w.1.2 w.2) := by
  apply Measurable.of_eval
  intro i
  have hp : Measurable (fun w : (Vec m × Vec a) × Vec a => w.1.1) := measurable_fst.fst
  have hc := ((measurable_pi_apply i).comp h.offset).comp hp
  have hs := ((measurable_pi_apply i).comp h.slope).comp hp
  have ht := ((measurable_pi_apply i).comp h.second).comp hp
  exact ((((measurable_pi_apply i).comp measurable_fst.snd).sub hc).sub
    (ht.mul ((measurable_pi_apply i).comp measurable_snd))).div hs

lemma value (hg : Measurable g) : Measurable (fun w : (Vec m × Vec a) × Vec a =>
    (V w.1.1).value g w.1.2 w.2) := by
  have ht : MeasurableSet {w : (Vec m × Vec a) × Vec a |
      UnitBox ((V w.1.1).A.solve w.1.2 w.2)} := by
    simp only [in_box]
    exact h.solve measurableSet_Icc
  exact Measurable.ite ht (hg.comp (h.joint.comp
    (measurable_fst.fst.prodMk (h.solve.prodMk measurable_snd)))) measurable_const

lemma read (hg : Measurable g) : Measurable (fun w : Vec m × Vec a => (V w.1).read g w.2) := by
  have hv : StronglyMeasurable (Function.uncurry
      fun w : Vec m × Vec a => fun t => (V w.1).value g w.2 t) :=
    (h.value hg).stronglyMeasurable
  exact (h.jac.comp measurable_fst).mul (hv.integral_prod_right (ν:=cubeLaw a)).measurable

end Family
end DR
end FourTerm
