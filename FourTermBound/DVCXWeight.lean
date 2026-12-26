module

public import FourTermBound.DVCXCubeDiff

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


lemma dropped_weight {w f : Vec m → ℝ} (hw : Continuous w) (hf : Continuous f)
    (hh : ∀ x, w x ≤ 1) (hc : ∀ x, |f x| ≤ 1) :
    |(∫ x, f x ∂cubeLaw m) - (∫ x, w x * f x ∂cubeLaw m)| ≤
      ∫ x, 1-w x ∂cubeLaw m := by
  rw [← integral_sub (cube_int hf) (cube_int (f:=fun x => w x*f x) (hw.mul hf)),← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (cube_int (f:=fun x => 1-w x) (continuous_const.sub hw))
  apply Eventually.of_forall
  intro x
  dsimp only
  rw [Real.norm_eq_abs,← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (hh x))]
  exact mul_le_of_le_one_right (sub_nonneg.mpr (hh x)) (hc x)

lemma move_cutoff {w : Vec m → ℝ} {f g : ℝ → Vec m → ℝ}
    (hw : Continuous w) (hh : ∀ x, w x ≤ 1) (hc : ∀ t x, |f t x| ≤ 1)
    (hf : ∀ t, Continuous (f t)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ x t, HasDerivAt (fun t => f t x) (g t x) t) {L R : ℝ}
    (hl : ∀ t ∈ Set.Icc (-1 : ℝ) 1, |∫ x, w x*g t x ∂cubeLaw m| ≤ L)
    (hb : (∫ x, 1-w x ∂cubeLaw m) ≤ R)
    {r : ℝ} (hr : |r| ≤ 1) :
    (∫ x, f 0 x ∂cubeLaw m) - (∫ x, f r x ∂cubeLaw m) ≤ L*|r| +2*R := by
  have hv := cube_mvt (f:=fun t x => w x * f t x) (g:=fun t x => w x * g t x)
    (fun t => hw.mul (hf t)) ((hw.comp continuous_snd).mul hg)
    (fun x t => (hd x t).const_mul _) hl hr
  have h₁ := abs_le.mp ((dropped_weight hw (hf 0) hh (hc 0)).trans hb)
  have h₂ := abs_le.mp ((dropped_weight hw (hf r) hh (hc r)).trans hb)
  linarith only [h₁.2,h₂.1,(abs_le.mp hv).2]

end CX
end FourTerm
