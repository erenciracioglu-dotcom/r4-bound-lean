module

public import FourTermBound.DVDSWalls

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

variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}

/-- DS (2) after affine reindexing of each continuous interval.
The right factor belongs to M and is evaluated on its original
modular labels. Both real factors act on all actual integer labels. -/
structure Return (O : Outputs S) where
  V : Plane I.n
  ℓ : ℕ
  size : ℓ ≤ vars p I.n O.a (S.n+S.s)
  D : DR.Pairs O.a (realPairs p) ℓ (exp (-(5*B p)))
  left : Factor (ℓ + outside S) m k
  middle : Factor (I.n + (S.n+S.s)) m k

namespace Return
variable (R : Return O)

def labels (u : Pt S.s) (v : Pt S.n) : Vec (S.n+S.s) :=
  Fin.append (asReal v) (asReal u)

def args (s : Vec I.n) (e : Vec 32) (u : Pt S.s) (v : Pt S.n) : Vec (outside S) :=
  Fin.append (Fin.append s e) (labels (S:=S) u v)

def leftAt (s : Vec I.n) (e : Vec 32) (u : Pt S.s) (v : Pt S.n) (x : Vec R.ℓ) :=
  R.left.eval (Fin.append x (args (S:=S) s e u v))

def middleAt (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) :=
  R.middle.eval (Fin.append (asReal i) (labels (S:=S) u v))

structure BoundedLeft (R : Return O) : Prop where
  hh : ∀ i j l, |(R.left.Z i).front.H j l| ≤ hessianPrice p
  small : ∀ (s : Vec I.n) (e : Vec 32), UnitBox s → UnitBox e →
    ∀ u ∈ S.J.support, ∀ v ∈ S.V.support, ∀ x, UnitBox x →
      Bounded (R.leftAt s e u v x).1 (hessianPrice p) ∧
      Bounded (R.leftAt s e u v x).2 (hessianPrice p)

lemma affine_labels (u : Pt S.s) :
    ∀ j, JointAffine fun (_ : Pt I.n) (v : Pt S.n) => labels (S:=S) u v j :=
  joint_append (T:=fun _ v => asReal v) (V:=fun _ _ => asReal u)
    (fun j => JointAffine.right (Affine.coord j)) (fun _ => JointAffine.const _)

lemma affine_args (e : Vec 32) (u : Pt S.s) :
    ∀ j, JointAffine fun (i : Pt I.n) (v : Pt S.n) =>
      args (S:=S) (R.V.solve (normalized I i) e) e u v j :=
  joint_append (T:=fun i _ => Fin.append (R.V.solve (normalized I i) e) e)
    (V:=fun _ v => labels (S:=S) u v) (joint_append
      (T:=fun i _ => R.V.solve (normalized I i) e) (V:=fun _ _ => e)
      (fun j => JointAffine.left (Plane.solve_affine I R.V e j))
      (fun _ => JointAffine.const _)) (affine_labels u)

lemma middle_joint (u : Pt S.s) :
    ∃ G : Joint I.n S.n m k, ∀ i v, G.point i v = R.middleAt i u v :=
  R.middle.orbit (T:=fun i v => Fin.append (asReal i) (labels (S:=S) u v))
    (joint_append (T:=fun i _ => asReal i) (V:=fun _ v => labels (S:=S) u v)
      (fun j => JointAffine.left (Affine.coord j)) (affine_labels u))

lemma left_joint (e : Vec 32) (x : Vec R.ℓ) (u : Pt S.s) :
    ∃ G : Joint I.n S.n m k, ∀ i v,
      G.point i v = R.leftAt (R.V.solve (normalized I i) e) e u v x :=
  R.left.orbit (T:=fun i v =>
      Fin.append x (args (S:=S) (R.V.solve (normalized I i) e) e u v))
    (joint_append (T:=fun _ _ => x)
      (V:=fun i v => args (S:=S) (R.V.solve (normalized I i) e) e u v)
      (fun _ => JointAffine.const _) (R.affine_args e u))

end Return
end DS
end FourTerm
