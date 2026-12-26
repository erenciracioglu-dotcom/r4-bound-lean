module

public import FourTermBound.DVPhysicalBand
public import FourTermBound.DVDSJac

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS


namespace Band
variable (J : Band b n) {b' : ℝ} (L : Band b' n)

def region := Set.Icc J.left (J.left+J.width)
def content := ∏ i, J.width i
def inv (x : Vec n) (i : Fin n) := (x i - J.left i)/J.width i

lemma content_pos : 0 < J.content := prod_pos fun i _ => J.pos i

lemma region_meas : MeasurableSet J.region := measurableSet_Icc

lemma region_closed : IsClosed J.region := isClosed_Icc

lemma param_cont : Continuous J.param := by unfold param; fun_prop

lemma param_mem (x : Vec n) : J.param x ∈ J.region ↔ UnitBox x := by
  constructor
  · intro h i
    have hl := h.1 i
    have hr := h.2 i
    simp only [param,Pi.add_apply,le_add_iff_nonneg_right,add_le_add_iff_left] at hl hr
    exact ⟨nonneg_of_mul_nonneg_right hl (J.pos i),
      (mul_le_mul_iff_right₀ (J.pos i)).mp (hr.trans_eq (mul_one _).symm)⟩
  intro hx
  exact ⟨fun i => le_add_of_nonneg_right (mul_nonneg (J.pos i).le (hx i).1),
    fun i => add_le_add le_rfl (mul_le_of_le_one_right (J.pos i).le (hx i).2)⟩

lemma region_present : J.region.Nonempty :=
  ⟨J.param 0,(J.param_mem _).mpr fun _ => ⟨le_rfl,zero_le_one⟩⟩

lemma undo (x : Vec n) : J.param (J.inv x) = x := by
  funext i
  rw [param,inv,mul_div_cancel₀ _ (J.pos i).ne',add_sub_cancel]

lemma inv_cont : Continuous J.inv := by
  unfold inv
  fun_prop

def diag : Plane n where
  base := J.left
  A := Matrix.diagonal J.width
  extra := 0

lemma diag_det : J.diag.A.det = J.content := Matrix.det_diagonal

lemma diag_jac : J.diag.jac = J.content⁻¹ := by
  rw [Plane.jac,J.diag_det,abs_of_pos (inv_pos.mpr J.content_pos)]

lemma diag_image (s : Vec n) : J.diag.image s 0 = J.param s := by
  funext i
  simp [diag,Plane.image,Plane.root,mat,Matrix.mulVec_diagonal,param]

theorem change_variables {F : Vec n → ℝ} (hf : Measurable F)
    (hi : Integrable (fun t => F (J.param t)) (cubeLaw n)) :
    Expected volume (J.region.indicator F)
      (J.content * ∫ t, F (J.param t) ∂cubeLaw n) := by
  have hd := J.diag_det.symm ▸ J.content_pos
  have hu := J.diag.substitute (ne_of_gt hd) 0 (hf.indicator J.region_meas) hi
    (by intro s; simp only [J.diag_image,Set.indicator,J.param_mem])
  have hv := Expected.mul J.content hu
  simp only [diag_jac,← mul_assoc,mul_inv_cancel₀ J.content_pos.ne',one_mul] at hv
  exact hv

end Band
end DN
end FourTerm
