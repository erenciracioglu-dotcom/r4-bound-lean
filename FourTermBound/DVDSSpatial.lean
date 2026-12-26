module

public import FourTermBound.DVDSFactor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory DT CX
attribute [local irreducible] K E B P T rank
namespace DS

variable {n p : ℕ}

/-- The spatial part of DR, in unit interval labels after reindexing
each of the original progression intervals. -/
structure Plane (n : ℕ) where
  base : Vec n
  A : Matrix (Fin n) (Fin n) ℝ
  extra : Fin n → Vec 32

namespace Plane
variable (V : Plane n)

def root (w : Vec 32) := V.base + mat V.extra w
def image (s : Vec n) (w : Vec 32) := V.root w + V.A.mulVec s
def jac := |V.A.det⁻¹|

def offset (w : Vec 32) (j : Fin n) := - ∑ i, V.A⁻¹ j i * V.root w i
def solve (y : Vec n) (w : Vec 32) : Vec n :=
  fun j => height (V.A⁻¹ j) (V.offset w j) y

structure Controlled (p : ℕ) (V : Plane n) : Prop where
  nonsingular : V.A.det ≠ 0
  small : ∀ i j, |V.A i j| ≤ 2
  inverse : ∀ i, ∑ j, |V.A⁻¹ i j| ≤ exp (B p^13)
  jac : V.jac ≤ exp (B p^13)

lemma solve_eq (y : Vec n) (w : Vec 32) :
    V.solve y w = (V.A⁻¹).mulVec (y-V.root w) := by
  funext j
  simp only [solve,height,offset,Matrix.mulVec,dotProduct,Pi.sub_apply,mul_sub,sum_sub_distrib]
  ring

lemma undo (h : V.A.det ≠ 0) (s : Vec n) (w : Vec 32) :
    V.solve (V.image s w) w = s := by
  rw [solve_eq,image,add_sub_cancel_left,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec]

lemma restore (h : V.A.det ≠ 0) (y : Vec n) (w : Vec 32) :
    V.image (V.solve y w) w = y := by
  rw [image,solve_eq,Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr h),Matrix.one_mulVec,add_sub_cancel]

lemma solve_affine (I : Box) (V : Plane I.n) (w : Vec 32) (j : Fin I.n) :
    Affine (fun i => V.solve (normalized I i) w j) := by
  apply (Affine.const _).add
  simp only [normalized,div_eq_mul_inv]
  exact Affine.sum _ _ fun l => ((Affine.coord l).mul_right _).mul_left _

end Plane
end DS
end FourTerm
