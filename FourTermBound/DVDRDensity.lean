module

public import FourTermBound.DVDRPoint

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

lemma Family.integrable (h : Family V) (hc : Chosen V l κ)
    (hk : 0 < κ) (hu : κ ≤ 1) (hl : a+3 ≤ l) :
    Integrable (fun x => (V x).A.jac) (cubeLaw m) := by
  let W := hc.selection hk
  apply (W.estimate hk hu hl).1.mono' h.jac.aestronglyMeasurable
  apply (W.good hk (by omega)).mono
  intro x hx
  rw [Real.norm_of_nonneg (V x).A.jac_nonneg]
  exact ((V x).A.jac_le hx).trans (pow_le_pow_right₀ hx.large (Nat.le_succ a))

variable (h : Family V) (hi : Integrable (fun x => (V x).A.jac) (cubeLaw m))

include h hi

lemma density_int (p : Vec a) :
    Integrable (density V p) ((cubeLaw m).prod (cubeLaw a)) := by
  apply (hi.comp_fst (ν:=cubeLaw a)).mono' (h.density_meas p).aestronglyMeasurable
  apply Eventually.of_forall
  intro w
  rw [Real.norm_of_nonneg (density_pos V p w)]
  unfold density
  split
  · exact le_rfl
  exact Plane.jac_nonneg _

lemma law_finite (p : Vec a) : IsFiniteMeasure (fiberLaw V p) := by
  have hj := ofReal_integral_eq_lintegral_ofReal (density_int h hi p)
    (Eventually.of_forall (density_pos V p))
  have hf := isFiniteMeasure_withDensity (by exact hj.symm.trans_ne ENNReal.ofReal_ne_top)
  unfold fiberLaw
  infer_instance

end DR
end FourTerm
