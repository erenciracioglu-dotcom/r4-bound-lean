module

public import FourTermBound.DVCXAdjustment

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}


/-- Real quadratic coordinates on the unit cube. H is the full Hessian. -/
structure Form (m : ℕ) where
  c : ℝ
  l : Vec m
  H : Hess m
  symm : ∀ i j, H i j = H j i

def Form.eval (f : Form m) (x : Vec m) :=
  f.c + ∑ i, (f.l i*x i + (∑ j, f.H i j * x j) * x i / 2)

def Form.grad (f : Form m) (x : Vec m) : Vec m :=
  fun i => f.l i + ∑ j, f.H i j * x j

def values (P : Fin a → Form m) (x : Vec m) : Vec a := fun j => (P j).eval x

def pencil (P : Fin a → Form m) (Q : Fin b → Form m) : Pencil a b m where
  toFun x i j := (∑ u, x.1 u * (P u).H i j) + ∑ v, x.2 v * (Q v).H i j
  map_add' x y := by
    ext i j
    simp only [Prod.fst_add,Prod.snd_add,Pi.add_apply,add_mul,sum_add_distrib]
    exact add_add_add_comm _ _ _ _
  map_smul' x y := by
    ext i j
    simp only [Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,mul_assoc,
      RingHom.id_apply,← mul_sum,mul_add]

lemma pencil_eq (P : Fin a → Form m) (Q : Fin b → Form m) (u : Vec a) (i j : Fin m) :
    pencil P Q (u,0) i j = ∑ l, u l * (P l).H i j := by simp [pencil]

lemma pencil_column (P : Fin a → Form m) (Q : Fin b → Form m) (i : Fin b) :
    pencil P Q (0,basis i) = (Q i).H := by
  ext l j
  simp [pencil,basis]

/-- The row-by-column Hessian block for each primary output contains
disjoint product pairs, with no interference from the other outputs. -/
structure Blocks (P : Fin a → Form m) (l : ℕ) (κ : ℝ) where
  row : Fin a → Fin l → Fin m
  col : Fin a → Fin l → Fin m
  diag : ∀ j i, κ ≤ |(P j).H (row j i) (col j i)|
  off : ∀ j i i', i ≠ i' → ∀ v, (P v).H (row j i) (col j i') = 0
  free : ∀ j i v, v ≠ j → (P v).H (row j i) (col j i) = 0

end CX
end FourTerm
