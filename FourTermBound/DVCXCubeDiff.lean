module

public import FourTermBound.DVCXAxis
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}


lemma in_cube : ∀ᵐ x ∂cubeLaw m, x ∈ Set.Icc (0 : Vec m) 1 :=
  ae_restrict_mem measurableSet_Icc

lemma cube_int {f : Vec m → ℝ} (h : Continuous f) : Integrable f (cubeLaw m) := by
  obtain ⟨C,hc⟩ := (isCompact_Icc (a:=(0 : Vec m)) (b:=1)).exists_bound_of_continuousOn
    h.continuousOn
  exact (integrable_const C).mono' h.aestronglyMeasurable (in_cube.mono hc)

lemma cube_diff {f g : ℝ → Vec m → ℝ} (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (fun t => f t x) (g t x) t) (t : ℝ) :
    HasDerivAt (fun s => ∫ x, f s x ∂cubeLaw m) (∫ x, g t x ∂cubeLaw m) t := by
  let U := Metric.closedBall t 1
  have hu : U ∈ nhds t := Metric.closedBall_mem_nhds _ zero_lt_one
  have hk : IsCompact (U ×ˢ Set.Icc (0 : Vec m) 1) :=
    (isCompact_closedBall _ _).prod isCompact_Icc
  obtain ⟨C,hc⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  have h₁ : Continuous (g t) := hg.comp (continuous_const.prodMk continuous_id)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=f) (F':=g)
    hu (Eventually.of_forall fun u => (hf u).aestronglyMeasurable) (cube_int (hf t))
    h₁.aestronglyMeasurable (in_cube.mono fun x hx u hu' => hc (u,x) ⟨hu',hx⟩)
    (integrable_const C) (Eventually.of_forall fun x u _ => hd x u)).2

lemma cube_mvt {f g : ℝ → Vec m → ℝ} (hf : ∀ t, Continuous (f t))
    (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (fun t => f t x) (g t x) t) {L : ℝ}
    (hl : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |∫ x, g t x ∂cubeLaw m| ≤ L)
    {r : ℝ} (hr : |r| ≤ 1) :
    |(∫ x, f 0 x ∂cubeLaw m) - (∫ x, f r x ∂cubeLaw m)| ≤ L*|r| := by
  have ht := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (cube_diff hf hg hd t).hasDerivWithinAt)
    (fun t h => by rw [Real.norm_eq_abs]; exact hl t h)
    (abs_le.mp hr) (show (0:ℝ) ∈ Set.Icc (-1:ℝ) 1 by constructor <;> norm_num)
  simpa only [Real.norm_eq_abs,zero_sub,abs_neg] using ht

end CX
end FourTerm
