module

public import FourTermBound.DVProgSite
public import FourTermBound.DVTileOrbit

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

attribute [local irreducible] npowRec

variable {Q : Quad d} {P : Tile.Pulse}

lemma arg_quad (Q : Quad d) (Y : Table (d+n)) :
    Quadratic (fun p => Q.eval (arg d n Y p)) := by
  have hq : Quadratic Q.eval := ⟨Q, fun _ => rfl⟩
  apply Quadratic.substitute hq (φ:=arg d n Y)
  intro i
  let f : Pt (d+n) →+ Pt d :=
    { toFun := arg d n Y
      map_zero' := by ext i; simp [arg,left,zero_vecMul]
      map_add' := by intros; ext j; simp [arg,left,add_vecMul,add_comm] }
  exact Affine.intCoord f i

def onlyLast (d n : ℕ) : Pt n →+ Vec (d+n) where
  toFun x := asReal (Fin.append 0 x)
  map_zero' := by
    ext i
    cases i using Fin.addCases <;> simp [asReal]
  map_add' x y := by
    ext i
    cases i using Fin.addCases <;> simp [asReal]

lemma raw_eq (d : ℕ) (c x : Pt n) :
    asReal (raw d c x) = onlyLast d n c - onlyLast d n x :=
  map_sub (onlyLast d n) c x

lemma affine (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (Y : Table (d+I.n))
    (c : Pt I.n) (j) : Affine (fun x => lift I V Y c x j) := by
  let f := (Mesh.index (Y*boxMat I V)).toAddMonoidHom.comp (onlyLast d I.n)
  let g : Pt I.n →+ ℝ := { toFun := fun x => f x j,
                            map_zero' := by simp,
                            map_add' := by intros; simp }
  simp only [lift,raw_eq,map_sub,Pi.sub_apply]
  exact (Affine.const _).sub (Affine.hom g)

end DG.Progression
end FourTerm
