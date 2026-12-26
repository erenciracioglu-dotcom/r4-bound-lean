module

public import FourTermBound.DVDOAffine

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

namespace Chart
variable (A : Chart p w U)

open Cubes Cubes.Count FiberSum.LinearMesh
variable {j : ℕ}

open Matrix FiberSum FiberSum.Split DM
variable {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}

lemma vertex_size (hx : In (rows X) A.box.sites) (k : Fin A.total) (r : Var j) :
    |(X k r:ℝ)| ≤ A.sides k := by
  have he (s) : 0 ≤ atFace (X k) s ∧ atFace (X k) s < A.sides k := by
    rw [← face_eq]
    exact (A.box.mem _).mp (hx s) k
  have h₀ := he ∅
  simp only [atFace,sum_empty,add_zero] at h₀
  have hl : |X k r| ≤ (A.sides k:ℤ) := by
    rw [abs_le]
    cases r with
    | none => omega
    | some i =>
      have hs := he {i}
      simp only [atFace,sum_singleton] at hs
      omega
  exact_mod_cast hl

lemma rescaled_var (X : Table A.total j) (i : Fin I.n) (r : Var j) (k : Fin A.total) :
    FiberSum.rescale (affine X) (A.mesh i) (I.H i) r (some k) =
      ((X k r:ℝ)/A.sides k)*A.radius (some k) := by
  have hh : (I.H i:ℝ) ≠ 0 := by exact_mod_cast (I.pos i).ne'
  have ht : (A.sides k:ℝ) ≠ 0 := by exact_mod_cast (A.side_pos k).ne'
  simp only [FiberSum.rescale,affine,of_apply,mesh,pitch,hom,rows]
  field_simp

lemma all_entries (hx : In (rows X) A.box.sites) (i : Fin I.n) (r : Var j)
    (k : Var A.total) :
    |FiberSum.rescale (affine X) (A.mesh i) (I.H i) r k| ≤ A.radius k := by
  cases k with
  | none =>
    have hh : (I.H i:ℝ) ≠ 0 := by exact_mod_cast (I.pos i).ne'
    rw [FiberSum.rescale,of_apply,mesh_root,mul_div_cancel_right₀ _ hh,radius]
    cases r <;> simp [affine,hom]
  | some k =>
    rw [A.rescaled_var,abs_mul,abs_of_pos (A.radius_pos _)]
    apply mul_le_of_le_one_left (A.radius_pos _).le
    have ht : (0:ℝ) < A.sides k := by exact_mod_cast A.side_pos k
    rw [abs_div,abs_of_pos ht,div_le_one ht]
    exact A.vertex_size hx _ _

lemma radius_le (k : Var A.total) : A.radius k ≤ 1 := by
  cases k with
  | none => exact le_rfl
  | some k =>
    rw [radius]
    split
    · exact le_rfl
    have he := (E_size A.big).1
    rw [sigma,exp_le_one_iff]
    linarith only [he,A.big]

lemma entries_cap (hx : In (rows X) A.box.sites) (i : Fin I.n) (r : Var j)
    (k : Var A.total) (hb : B p ≤ b) :
    |FiberSum.rescale (affine X) (A.mesh i) (I.H i) r k| ≤ exp (2*b^11) :=
  ((A.all_entries hx i r k).trans (A.radius_le k)).trans
    (one_le_exp (mul_nonneg (by norm_num) (pow_nonneg (by linarith only [A.big,hb]) _)))

lemma core_det (hj : j ≤ 3) (X : Table A.total j) (i : Fin I.n) :
    (Split.core (A.pivotSlots hj) (affine X) (A.mesh i) (I.H i)).det =
      ((Cube.pivot (select (rows X) A.extra) (Layout.minor hj)).det:ℝ)/(T p:ℝ)^j := by
  rw [Split.core,rescale_det,A.left_det]
  simp only [Function.comp_apply]
  rw [A.mesh_product]
  have hh : (I.H i:ℝ) ≠ 0 := by exact_mod_cast (I.pos i).ne'
  have ht := (time_pos p).ne'
  field_simp

end Chart
end DN
end FourTerm
