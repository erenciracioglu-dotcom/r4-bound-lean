module

public import FourTermBound.DVDRDensity
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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

theorem canonical (h : Family V) (hi : Integrable (fun x => (V x).A.jac) (cubeLaw m))
    (g : Vec m → ℝ) (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (p : Vec a) :
    Expected (cubeLaw m) (fun x => (V x).read g p) (∫ z, g z ∂fiberLaw V p) := by
  let F (w : Vec m × Vec a) := density V p w * g (point V p w)
  have he : ∀ x, (V x).read g p = ∫ t, F (x,t) ∂cubeLaw a := by
    intro x
    rw [View.read,← integral_const_mul]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro t
    by_cases hi' : UnitBox ((V x).A.solve p t) <;>
      simp [F,density,point,lift,View.value,hi']
  have hf : Integrable F ((cubeLaw m).prod (cubeLaw a)) := by
    apply (density_int h hi p).mono'
      ((h.density_meas p).mul (hg.comp (h.point_meas p))).aestronglyMeasurable
    apply Eventually.of_forall
    intro w
    change ‖density V p w * g (point V p w)‖ ≤ density V p w
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (density_pos _ _ _)]
    exact mul_le_of_le_one_right (density_pos _ _ _) (hb _)
  simp_rw [he]
  refine ⟨hf.integral_prod_left,?_⟩
  rw [fiberLaw,integral_map (h.point_meas p).aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul (h.density_meas p).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_prod F hf]
  simp only [ENNReal.toReal_ofReal (density_pos V p _),smul_eq_mul,F]

def displayLaw (h : Family V) (hc : Chosen V l κ)
    (hk : 0 < κ) (hu : κ ≤ 1) (hl : a+3 ≤ l) : Display (fiberLaw V) l κ where
  V := V
  chosen := hc
  solve := canonical h (h.integrable hc hk hu hl)

end DR
end FourTerm
