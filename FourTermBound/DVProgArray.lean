module

public import FourTermBound.DVMeshTable
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

def left (d n : ℕ) (p : Pt (d+n)) : Pt d := fun i => p (Fin.castAdd n i)
def right (d n : ℕ) (p : Pt (d+n)) : Pt n := fun j => p (Fin.natAdd d j)

lemma left_pair (u : Pt d) (x : Pt n) : left d n (Fin.append u x) = u :=
  funext fun i => Fin.append_left _ _ i
lemma right_pair (u : Pt d) (x : Pt n) : right d n (Fin.append u x) = x :=
  funext fun j => Fin.append_right _ _ j

lemma split (p : Pt (d+n)) : Fin.append (left d n p) (right d n p) = p := by
  ext i
  cases i using Fin.addCases <;> simp only [Fin.append_left,Fin.append_right] <;> rfl

lemma eq_pair {p q : Pt (d+n)} (h : left d n p = left d n q)
    (h' : right d n p = right d n q) : p = q := by
  rw [← split p,h,h',split]

def periods (I : Box) (j : Fin I.n) := ((4*I.H j:ℕ):ℤ)
def boxMat (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) : Table (d+I.n) :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 1 V 0 (diagonal (periods I)))

lemma box_det (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) :
    (boxMat I V).det = ∏ j, periods I j := by
  rw [boxMat,det_reindex_self,det_fromBlocks_zero₂₁,det_one,one_mul,det_diagonal]

lemma inl (i : Fin d) : finSumFinEquiv.symm (Fin.castAdd n i) = Sum.inl i := by
  apply finSumFinEquiv.symm_apply_eq.mpr
  rfl

lemma inr (j : Fin n) : finSumFinEquiv.symm (Fin.natAdd d j) = Sum.inr j := by
  apply finSumFinEquiv.symm_apply_eq.mpr
  rfl

lemma first_row (p : Pt (d+I.n)) :
    left d I.n (vecMul p (boxMat I V)) = left d I.n p := by
  ext i
  simp only [left,vecMul_apply,dotProduct,Matrix.col_apply,Fin.sum_univ_add,boxMat,
    reindex_apply,submatrix_apply,inl,inr,fromBlocks_apply₁₁,fromBlocks_apply₂₁]
  simp [Matrix.one_apply]

lemma last_row (p : Pt (d+I.n)) (j : Fin I.n) :
    right d I.n (vecMul p (boxMat I V)) j =
      vecMul (left d I.n p) V j + periods I j * right d I.n p j := by
  simp only [right,vecMul_apply,dotProduct,Matrix.col_apply,Fin.sum_univ_add,boxMat,
    reindex_apply,submatrix_apply,inl,inr,fromBlocks_apply₁₂,fromBlocks_apply₂₂]
  simp [left,diagonal_apply,mul_comm]

end DG.Progression
end FourTerm
