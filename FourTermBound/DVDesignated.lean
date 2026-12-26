module

public import FourTermBound.DVProductMinor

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
variable {e : Moving j × Bool → Fin n}

lemma linear_var (X : Table n j) (i : Fin n) :
    linear (rows X) (unitAt (some i)) = X i := by
  funext s
  exact Cube.unit (some i) (hom (rows X) s)

lemma linear_root (X : Table n j) : linear (rows X) (unitAt none) = unitAt none := by
  funext s
  exact Cube.unit none (hom (rows X) s)

def mono (i k : Var n) := tensor (unitAt i) (unitAt k)

theorem product_column (X : Table n j) (t : Moving j) :
    (squareMatrix e X).col (location t) =
      square (rows X) (mono (some (e (t,false))) (some (e (t,true)))) := by
  rw [square,AddMonoidHom.comp_apply,mono,pull_tensor,linear_var,linear_var]
  exact funext (fun r => square_moving X r t)

theorem constant_column (X : Table n j) :
    (squareMatrix e X).col (root j) = square (rows X) (mono none none) := by
  rw [square,AddMonoidHom.comp_apply,mono,pull_tensor,linear_root]
  funext r
  change unitAt (root j) r = gather (tensor (unitAt none) (unitAt none)) r
  rcases r with (_|i)|p <;> simp [unitAt,gather,root,tensor]

variable {I : Box} {V : Progressions I.n}

/-- The indices designate actual spatial axes for the index test, and
distinct independent parameters for each factor on each real output. -/
structure Layout (I : Box) (j a L : ℕ) where
  kernel : Fin 32 → Fin I.n
  kernel_inj : Function.Injective kernel
  kernel_size : ∀ k, I.H (kernel k) = L
  pairs : Fin a → Moving j × Bool → Fin I.n
  pairs_inj : ∀ z, Function.Injective (pairs z)
  pairs_size : ∀ z k, I.H (pairs z k) = L

namespace Layout
variable {a : ℕ} (D : Layout I j a L)

def trial (X : Table I.n j) := select (rows X) D.kernel

def minor (hj : j ≤ 3) : Fin j → Fin 32 :=
  Fin.castLE (show j ≤ 32 by omega)

def Good (hj : j ≤ 3) (b : ℝ) (X : Table I.n j) :=
  exp (-(b^4)) * (L:ℝ)^j ≤ |((Cube.pivot (D.trial X) (minor hj)).det:ℝ)| ∧
  Full (D.trial X) ∧ (index (D.trial X):ℝ) ≤ exp (b^4) ∧
  ∀ z, exp (-(b^4)) ≤ |(scaled (D.pairs z) X L).det|

end Layout
end Count
end Cubes
end FourTerm
