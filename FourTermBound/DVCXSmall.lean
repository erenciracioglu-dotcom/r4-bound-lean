module

public import FourTermBound.DVCXVector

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

variable {i : Fin a} {z u : ℝ}

lemma uniform_z (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin a)
    {F : Trial a b} (hf : ContDiff ℝ 1 F) (hu : 0 < u) :
    ∃ z : ℝ, 0 < z ∧ ∀ t ∈ Set.Icc (-1 : ℝ) 1, ∀ x ∈ Set.Icc (0:Vec m) 1,
      ∀ e : Coefs a b, ‖e‖ ≤ z/u → |fderiv ℝ F (path P Q i t x) e| ≤ 1 := by
  have ht : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : Vec m) 1) :=
    isCompact_Icc.prod isCompact_Icc
  have hv := (hf.continuous_fderiv one_ne_zero).comp (path_smooth P Q i).continuous
  obtain ⟨L,hL⟩ := ht.exists_bound_of_continuousOn hv.continuousOn
  have hp : 0 < |L|+1 := by positivity
  refine ⟨u/(|L|+1),by positivity,fun t ht x hx e he => ?_⟩
  rw [← Real.norm_eq_abs]
  apply ((fderiv ℝ F (path P Q i t x)).le_opNorm e).trans
  have hb : ‖fderiv ℝ F (path P Q i t x)‖ ≤ |L|+1 :=
    (hL (t,x) ⟨ht,hx⟩).trans ((le_abs_self L).trans (le_add_of_nonneg_right zero_le_one))
  apply (mul_le_mul hb he (norm_nonneg _) hp.le).trans
  field_simp
  exact le_rfl

namespace Residual
variable (S : Residual P Q i z)

lemma trial_compare {F : Trial a b} (hf : ContDiff ℝ 1 F) (u t : ℝ) (x : Vec m) :
    (∑ k, S.v u k x * partD k (fun y => F (path P Q i t y)) x) -
      S.weight u x * inDirection P Q i F t x =
        fderiv ℝ F (path P Q i t x) (S.err u x) := by
  simp only [err,trial_part hf,map_sub,map_sum,map_smul,smul_eq_mul,inDirection]

end Residual
end CX
end FourTerm
