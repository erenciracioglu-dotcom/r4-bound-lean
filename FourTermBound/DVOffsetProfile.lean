module

public import FourTermBound.DVShiftedTent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
namespace LinearMesh
open Cubes.Hat MeasureTheory Smoothing
variable {D a x y K : ℝ} {p : ℤ → ℝ} {s : Finset ℤ}

namespace Offset
variable {c h : ℝ}


/-- Center and half-width after rescaling to the input unit D. -/
structure Profile (a c h : ℝ) : Prop where
  nn : 0 ≤ a
  pos : 0 < h
  inside : |c|+h ≤ 2
  large : 1 ≤ exp a * h

def bump (c h x : ℝ) := tent h (x-c) / h

lemma area (hh : 0 < h) : (∫ x, bump c h x) = 1 := by
  simp only [bump,sub_eq_add_neg]
  rw [integral_div,integral_add_right_eq_self,CX.integral_tent hh,div_self hh.ne']

lemma Profile.scalar (hp : Profile a c h) (hd : 2*exp a ≤ D) :
    Sample D (2*a+3) (weight D (D*c) (D*h)) := by
  have h1 := one_le_exp hp.nn
  have hD : 0 < D := by linarith only [h1,hd]
  apply sample (by linarith only [h1,hd]) hp.nn
  · linarith only [mul_le_mul_of_nonneg_right hd hp.pos.le,hp.large]
  · rw [abs_mul,abs_of_pos hD,← mul_add,mul_comm 2]
    exact mul_le_mul_of_nonneg_left hp.inside hD.le
  linarith only [mul_le_mul_of_nonneg_left hp.large hD.le]

lemma Profile.cost (hp : Profile a c h) : h⁻¹ ≤ exp a ∧ h⁻¹*h⁻¹ ≤ exp (2*a+3) := by
  have h1 : h⁻¹ ≤ exp a := by rw [inv_eq_one_div,div_le_iff₀ hp.pos]; exact hp.large
  refine ⟨h1,(mul_le_mul h1 h1 (inv_nonneg.mpr hp.pos.le) (exp_pos a).le).trans ?_⟩
  rw [← exp_add,exp_le_exp]
  linarith only

variable {ι : Type} {v w : ι → ℝ}

lemma shape (hp : ∀ i, Profile a (v i) (w i)) :
    Shape (fun i => bump (v i) (w i)) (2*a+3) := by
  constructor
  · exact fun i x => div_nonneg (tent_range (hp i).pos _).1 (hp i).pos.le
  · intro i x
    rw [bump,abs_div,abs_of_pos (hp i).pos,abs_of_nonneg (tent_range (hp i).pos _).1,div_eq_mul_inv]
    apply (mul_le_of_le_one_left (inv_nonneg.mpr (hp i).pos.le) (tent_range (hp i).pos _).2).trans
    exact (hp i).cost.1.trans (exp_monotone (by linarith only [(hp i).nn]))
  · intro i x y
    rw [bump,bump,← sub_div,abs_div,abs_of_pos (hp i).pos]
    apply (div_le_div_of_nonneg_right (tent_lip (hp i).pos _ _) (hp i).pos.le).trans
    rw [sub_sub_sub_cancel_right,div_eq_mul_inv,div_eq_mul_inv,mul_assoc,mul_comm]
    exact mul_le_mul_of_nonneg_right (hp i).cost.2 (abs_nonneg _)
  intro i x hx
  rw [bump,tent_off (hp i).pos (by linarith only [(hp i).inside,hx,abs_sub_abs_le_abs_sub x (v i)]),
    zero_div]

lemma total (hp : ∀ i, Profile a (v i) (w i)) :
    Normalized (fun i => bump (v i) (w i)) := fun i => area (hp i).pos

end Offset
end LinearMesh
end FiberSum
end FourTerm
