module

public import FourTermBound.DVCXSmall
public import FourTermBound.DVCXByParts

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

lemma compare_cube {f g : Vec m → ℝ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x ∈ Set.Icc (0 : Vec m) 1, |f x - g x| ≤ 1) :
    |∫ x, g x ∂cubeLaw m| ≤ |∫ x, f x ∂cubeLaw m| + 1 := by
  have h : |(∫ x, f x ∂cubeLaw m) - ∫ x, g x ∂cubeLaw m| ≤ 1 := by
    rw [← integral_sub (cube_int hf) (cube_int hg),← Real.norm_eq_abs]
    apply (norm_integral_le_of_norm_le_const (C:=1) _).trans
    · simp
    exact in_cube.mono fun x hx => by simp only [Real.norm_eq_abs]; exact he x hx
  have ht := abs_sub (∫ x, f x ∂cubeLaw m) ((∫ x, f x ∂cubeLaw m) - (∫ x, g x ∂cubeLaw m))
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add le_rfl h)

namespace Residual
variable (S : Residual P Q i z)

theorem weighted_integral {F : Trial a b} (hf : ContDiff ℝ 1 F) (hc : ∀ y, |F y| ≤ 1)
    {t : ℝ} (hu : 0 < u)
    (he : ∀ x ∈ Set.Icc (0:Vec m) 1, ∀ e : Coefs a b, ‖e‖ ≤ z/u →
      |fderiv ℝ F (path P Q i t x) e| ≤ 1) :
    let n := Projection.degree (Fintype.card (Others i b))
    |∫ x, S.weight u x * inDirection P Q i F t x ∂cubeLaw m| ≤
      m * (2*(1/u) + 2*(1/u)*2^(n+n)) + 1 := by
  let g (x : Vec m) := F (path P Q i t x)
  have hg : ContDiff ℝ 1 g := trial_smooth hf t
  have hb := parts_sum (S.v_ratio hu) (S.v_size hu) hg (fun x => hc _)
  have hd : Continuous (inDirection P Q i F t) := by
    exact ((hf.continuous_fderiv one_ne_zero).comp (path_at_cont P Q i t)).clm_apply
      (continuous_const (y:=(basis i,(0 : Vec b))))
  apply le_trans _ (add_le_add hb le_rfl)
  apply compare_cube _ ((S.weight_cont hu).mul hd)
  · intro x hx
    unfold g
    rw [Pi.mul_apply,S.trial_compare hf]
    exact he x hx _ (S.err_bound hu x)
  exact continuous_finsetSum _ fun k _ =>
    (S.v_ratio hu k).smooth.continuous.mul (part_cont hg k)

end Residual
end CX
end FourTerm
