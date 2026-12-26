module

public import FourTermBound.DVDOInputScale

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM
variable {j n : ℕ}

def affine (X : Table n j) : Matrix (Var j) (Var n) ℤ := Matrix.of (hom (rows X))

lemma mul_affine (X : Table n j) (v : Var n → ℤ) :
    (affine X).mulVec v = linear (rows X) v :=
  funext fun _ => Cube.dot_comm _ _

lemma affine_range (X : Table n j) :
    (affine X).mulVecLin.toAddMonoidHom.range = (linear (rows X)).range := by
  ext y
  rw [AddMonoidHom.mem_range,AddMonoidHom.mem_range]
  exact exists_congr (fun v => by rw [← mul_affine]; rfl)

lemma affine_det (X : Table n j) (e : Fin j ↪ Fin n) :
    ((affine X).submatrix id (Option.map e)).det =
      (Cube.pivot (rows X) e).det := by
  let M := (affine X).submatrix id (Option.map e)
  let u : Fin j ⊕ Unit ≃ Var j := (Equiv.optionEquivSumPUnit _).symm
  let L : Matrix Unit (Fin j) ℤ := Matrix.of (fun _ k => X (e k) none)
  have he : M.submatrix u u =
      Matrix.fromBlocks (Cube.pivot (rows X) e) 0 L 1 := by
    ext (i|⟨⟩) (k|⟨⟩)
    · rfl
    · rfl
    · rfl
    change (1:ℤ) = (1:Matrix Unit Unit ℤ) () ()
    simp
  change M.det = _
  rw [← det_submatrix_equiv_self u M,he,det_fromBlocks_zero₁₂,det_one,mul_one]

end Cubes.Count


open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)

open Cubes Cubes.Count FiberSum.LinearMesh
variable {j : ℕ}

open Matrix FiberSum FiberSum.Split DM
variable {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}

def selected (hj : j ≤ 3) : Fin j ↪ Fin A.total :=
  ⟨A.extra ∘ Layout.minor hj, A.extra_injective.comp
    (by intro i k h; exact Fin.ext (congrArg (@Fin.val 32) h))⟩

def pivotSlots (hj : j ≤ 3) : Var j ↪ Var A.total :=
  ⟨Option.map (A.selected hj),Option.map_injective (A.selected hj).injective⟩

lemma left_det (hj : j ≤ 3) (X : Table A.total j) :
    (left (A.pivotSlots hj) (affine X)).det =
      (Cube.pivot (select (rows X) A.extra) (Layout.minor hj)).det :=
  affine_det X (A.selected hj)

lemma mesh_product (hj : j ≤ 3) (i : Fin I.n) :
    (∏ k, A.mesh i (A.pivotSlots hj k)) =
      (I.H i:ℝ)^(Fintype.card (Var j))/(T p:ℝ)^j := by
  rw [Fintype.prod_option]
  change A.mesh i none * (∏ k, A.mesh i (some (A.extra (Layout.minor hj k)))) = _
  simp only [A.mesh_root,A.mesh_extra,prod_const,card_univ,Fintype.card_fin,Var,Fintype.card_option,
    div_pow,pow_succ]
  ring

end Chart
end DN
end FourTerm
