module

public import FourTermBound.DVSmallDet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}

open Matrix

def affineDet (X : Table j j) := (Cube.pivot (rows X) id).det

lemma affine_slope (j : ℕ) : Slope (affineDet (j:=j)) some := by
  apply slope_of_det (fun X => Cube.pivot (rows X) id)
  let f : Col j →+ (Fin j → ℤ) :=
    { toFun x i := x (some i)
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  intro X i
  refine ⟨i,f,?_⟩
  intro y
  ext r t
  by_cases ht : t=i <;> simp [Cube.pivot,rows,ht,f]

lemma affine_test (j : ℕ) : 1 ≤ |(affineDet (testPoint (some : Fin j → Var j)):ℝ)| := by
  have hh : Cube.pivot (rows (testPoint (some : Fin j → Var j))) id = (1:DK.Rows j) := by
    ext i k
    simp [Cube.pivot,rows,testPoint,unitAt,Matrix.one_apply]
  simp [affineDet,hh]

lemma full_pivot {X : Data n j} {p : Fin j → Fin n}
    (hp : (Cube.pivot X p).det ≠ 0) : Full X := by
  let M := Matrix.of fun i l => (X (some i) (p l):ℝ)
  have hm : (Int.castRingHom ℝ).mapMatrix (Cube.pivot X p) = M := by ext; rfl
  have hh : M.det ≠ 0 := by
    rw [← hm,← RingHom.map_det]
    exact Int.cast_ne_zero.mpr hp
  have hi : LinearIndependent ℝ M.row := by
    rw [← Matrix.vecMul_injective_iff,Matrix.vecMul_injective_iff_isUnit,
      Matrix.isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    exact hh
  exact full_of_select (p:=p) hi

lemma strong_full {X : Data n j} {p : Fin j → Fin n} (hL : 0 < L)
    (hp : exp (-(b^4)) * (L:ℝ)^j ≤ |((Cube.pivot X p).det:ℝ)|) : Full X :=
  full_pivot (p:=p) (Int.cast_ne_zero.mp (abs_pos.mp (lt_of_lt_of_le (by positivity) hp)))

variable {I : Box} {V : Progressions I.n}

theorem affine_small (h : DI.Slice b I V) (hb : 100 ≤ b) (hj : j ≤ 3)
    (hL : exp (b^3) ≤ L) {e : Fin j → Fin I.n} (hi : Function.Injective e)
    (he : ∀ k, I.H (e k) = L) :
    freq (cubes j V) (fun X =>
      |((Cube.pivot (rows X) e).det:ℝ)| < exp (-(b^4))*(L:ℝ)^j) ≤ exp (-1000*b) :=
  (sample V hi (weak b L (affineDet (j:=j)))).trans_le
    ((affine_slope j).slice (affine_test _) (slice_long h he) hb hL hj (by omega))

end Count
end Cubes
end FourTerm
