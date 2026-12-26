module

public import FourTermBound.DVDSAffine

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

variable {n r m a k : ℕ}
    {f g : Pt n → Pt r → ℝ}

/-- Horizontal degree one, central degree two on one list of real
coordinates. Integer labels are evaluated in their real embeddings. -/
structure Factor (a m k : ℕ) where
  X : Fin m → Form a
  Z : Fin k → Form a
  affine : ∀ j, (X j).H = 0

def Factor.eval (Q : Factor a m k) (x : Vec a) := (values Q.X x,values Q.Z x)

variable {T : Pt n → Pt r → Vec a}

lemma eval_affine (h : ∀ i, JointAffine fun x y => T x y i) {F : Form a} (hF : F.H = 0) :
    JointAffine (fun x y => F.eval (T x y)) := by
  simp only [Form.eval,hF,Pi.zero_apply,zero_mul,sum_const_zero,zero_div,add_zero]
  exact (JointAffine.const _).add (JointAffine.sum _ _ fun i => (h i).mul _)

lemma eval_mixed (h : ∀ i, JointAffine fun x y => T x y i) (F : Form a) :
    Mixed (fun x y => F.eval (T x y)) := by
  apply (JointAffine.const _).mixed.add
  apply Mixed.sum
  intro i
  apply ((h i).mul _).mixed.add
  simp only [div_eq_inv_mul]
  exact ((JointAffine.sum _ _ fun j => (h j).mul (F.H i j)).pair (h i)).scale _

theorem Factor.orbit (Q : Factor a m k) (h : ∀ i, JointAffine fun x y => T x y i) :
    ∃ G : Joint n r m k, ∀ x y, G.point x y = Q.eval (T x y) := by
  choose X Y hX hY hxy using fun i => eval_affine h (Q.affine i)
  let G : Joint n r m k :=
    ⟨fun x j => X j x,fun y j => Y j y,fun x y => values Q.Z (T x y),
      hX,hY,fun j => eval_mixed h (Q.Z j)⟩
  refine ⟨G,fun x y => Prod.ext ?_ rfl⟩
  funext j
  exact (hxy j x y).symm

lemma joint_append {b : ℕ} {V : Pt n → Pt r → Vec b}
    (h : ∀ i, JointAffine fun x y => T x y i) (h' : ∀ i, JointAffine fun x y => V x y i) :
    ∀ i, JointAffine fun x y => Fin.append (T x y) (V x y) i := by
  intro i
  cases i using Fin.addCases with
  | left i => simpa only [Fin.append_left] using h i
  | right i => simpa only [Fin.append_right] using h' i

end DS
end FourTerm
