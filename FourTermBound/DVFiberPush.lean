module

public import FourTermBound.DVFiberEstimate
public import Mathlib.MeasureTheory.Group.Integral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

variable {H : (α → ℝ) → ℝ}

def joint (M : Matrix α α ℝ) (N : Matrix α β ℝ) (f : α → ℝ → ℝ) (g : β → ℝ → ℝ)
    (H : (α → ℝ) → ℝ) (u : (α → ℝ) × (β → ℝ)) := integrand M N f g u.1 u.2 * H u.1

def graph (M : Matrix α α ℝ) (N : Matrix α β ℝ) (v : (α → ℝ) × (β → ℝ)) :=
  (M.mulVec v.1+N.mulVec v.2,v.2)

lemma joint_cont (hf : Shape f a) (hg : Shape g a) (hH : Continuous H) :
    Continuous (joint M N f g H) := by
  have hs : Continuous (fun u : (α → ℝ) × (β → ℝ) => solve M N u.1 u.2) :=
    continuous_const.matrix_mulVec (continuous_fst.sub (continuous_const.matrix_mulVec continuous_snd))
  exact ((hg.prod_cont.comp' continuous_snd).mul
    ((hf.prod_cont.comp' hs).div_const _)).mul (hH.comp' continuous_fst)

lemma joint_int (h : Minor M a) (hf : Shape f a) (hg : Shape g a) (hH : Continuous H) :
    Integrable (joint M N f g H) (volume.prod volume) := by
  apply (joint_cont hf hg hH).integrable_of_hasCompactSupport
  have hc : Continuous (graph M N) :=
    ((continuous_const.matrix_mulVec continuous_fst).add
      (continuous_const.matrix_mulVec continuous_snd)).prodMk continuous_snd
  apply HasCompactSupport.of_support_subset_isCompact
    ((hf.compact.isCompact.prod hg.compact.isCompact).image hc)
  rintro ⟨y,t⟩ ht
  have hh : density g t * (density f (solve M N y t) / |M.det|) * H y ≠ 0 := ht
  have hh' := left_ne_zero_of_mul hh
  have hu : density f (solve M N y t) ≠ 0 :=
    fun he => right_ne_zero_of_mul hh' (by rw [he,zero_div])
  refine ⟨(solve M N y t,t),⟨subset_tsupport _ hu,subset_tsupport _ (left_ne_zero_of_mul hh')⟩,?_⟩
  have hd : IsUnit M.det := isUnit_iff_ne_zero.mpr (abs_pos.mp ((exp_pos _).trans_le h.det))
  simp only [graph,solve,mulVec_mulVec,mul_nonsing_inv _ hd,one_mulVec,sub_add_cancel]

lemma change_linear (hM : M.det ≠ 0) (hH : Continuous H) :
    (∫ v, H (M.mulVec v)) = |M.det|⁻¹ * ∫ v, H v := by
  have hc : Continuous (Matrix.toLin' M) :=
    continuous_const.matrix_mulVec continuous_id
  have hi := integral_map (μ:=volume) hc.aemeasurable (f:=H) hH.aestronglyMeasurable
  rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hM,integral_smul_measure,
    ENNReal.toReal_ofReal (abs_nonneg _),abs_inv,smul_eq_mul] at hi
  exact hi.symm

theorem Minor.push_fixed (h : Minor M a) (hf : Shape f a)
    (hH : Continuous H) (t : β → ℝ) :
    (∫ y, kernel M N f y t * H y) =
      ∫ v, density f v * H (M.mulVec v+N.mulVec t) := by
  let G := fun y => density f (solve M N y t) * H y
  have hi : Continuous G := by
    have hc : Continuous (fun y => solve M N y t) :=
      continuous_const.matrix_mulVec (continuous_id.sub continuous_const)
    exact (hf.prod_cont.comp' hc).mul hH
  have hd := abs_pos.mp ((exp_pos _).trans_le h.det)
  have he : (fun y => kernel M N f y t * H y) = fun y => |M.det|⁻¹ * G y := by
    funext y
    unfold G kernel
    ring
  rw [he,integral_const_mul,← integral_add_right_eq_self G (N.mulVec t),
    ← change_linear (H:=fun v => G (v+N.mulVec t)) hd (hi.comp' (continuous_id.add continuous_const))]
  simp only [G,solve,add_sub_cancel_right,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    one_mulVec]

end FiberSum
end FourTerm
