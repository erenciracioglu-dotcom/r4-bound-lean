module

public import FourTermBound.DVRepaired

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT CX
namespace DS

variable {a b : ℕ} {r : ℝ}

def halfBasis (i : Fin a) : Vec a := fun j => basis i j / 2

lemma half_in (i : Fin a) : UnitBox (halfBasis i) := by
  intro j
  have hh := Form.basis_in i j
  rw [halfBasis]
  constructor <;> linarith only [hh.1,hh.2]

lemma double_in (i j : Fin a) : UnitBox (halfBasis i + halfBasis j) := by
  intro k
  have hh := Form.basis_in i k
  have he := Form.basis_in j k
  simp only [Pi.add_apply,halfBasis]
  constructor <;> linarith only [hh.1,hh.2,he.1,he.2]

lemma expand_diff (A : Form a) (x y : Vec a) :
    A.eval (x+y) - A.eval x - A.eval y + A.eval 0 =
      (∑ i, ∑ j, A.H i j*y j*x i)/2 + (∑ i, ∑ j, A.H i j*x j*y i)/2 := by
  simp only [Form.eval,Pi.add_apply,Pi.zero_apply,mul_zero,zero_div,zero_add,sum_const_zero,
    mul_add,add_mul,sum_add_distrib,sum_mul,add_div,← sum_div]
  ring

lemma half_sum (A : Form a) (i j : Fin a) :
    (∑ k, ∑ l, A.H k l * halfBasis j l * halfBasis i k) = A.H i j/4 := by
  simp [halfBasis,basis,mul_ite,ite_mul,ite_div]
  ring

lemma half_diff (A : Form a) (i j : Fin a) :
    A.eval (halfBasis i+halfBasis j) - A.eval (halfBasis i) - A.eval (halfBasis j) + A.eval 0 =
      A.H i j / 4 := by
  rw [expand_diff,half_sum,half_sum,A.symm i j]
  ring

end DS
end FourTerm
