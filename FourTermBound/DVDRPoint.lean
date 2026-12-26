module

public import FourTermBound.DVDRRefresh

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

variable {P : Vec m → Vec a} {K : Vec a → Measure (Vec m)}

def lift (V : Vec m → View a m) (p : Vec a) (w : Vec m × Vec a) :=
  (V w.1).A.solve p w.2

def point (V : Vec m → View a m) (p : Vec a) (w : Vec m × Vec a) :=
  (V w.1).join (lift V p w) w.2

def density (V : Vec m → View a m) (p : Vec a) (w : Vec m × Vec a) :=
  if UnitBox (lift V p w) then (V w.1).A.jac else 0

def fiberLaw (V : Vec m → View a m) (p : Vec a) :=
  (((cubeLaw m).prod (cubeLaw a)).withDensity
    (fun w => ENNReal.ofReal (density V p w))).map (point V p)

lemma density_pos (V : Vec m → View a m) (p : Vec a) (w : Vec m × Vec a) :
    0 ≤ density V p w := by
  unfold density
  split
  · exact Plane.jac_nonneg _
  exact le_rfl

namespace Family
variable (h : Family V)
include h

lemma lift_meas (p : Vec a) : Measurable (lift V p) := by
  have he : Measurable (fun w : Vec m × Vec a => ((w.1,p),w.2)) :=
    (measurable_fst.prodMk measurable_const).prodMk measurable_snd
  exact h.solve.comp he

lemma point_meas (p : Vec a) : Measurable (point V p) :=
  h.joint.comp (measurable_fst.prodMk ((h.lift_meas p).prodMk measurable_snd))

lemma density_meas (p : Vec a) : Measurable (density V p) := by
  have hu : MeasurableSet {w | UnitBox (lift V p w)} := by
    simp only [in_box]
    exact h.lift_meas p measurableSet_Icc
  exact Measurable.ite hu (h.jac.comp measurable_fst) measurable_const

end Family
end DR
end FourTerm
