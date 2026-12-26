module

public import FourTermBound.DVDSTariff
public import FourTermBound.DVDNProducts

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

def change (u v x : Vec a) : Vec a := fun i => u i + v i*x i

def rescale (A : Form a) (u v : Vec a) : Form a where
  c := A.eval u
  l i := A.grad u i * v i
  H i j := A.H i j * v i * v j
  symm i j := by rw [A.symm i j];ring

lemma commute (A : Form a) (x y : Vec a) :
    ∑ i, ∑ j, A.H i j*y j*x i = ∑ i, ∑ j, A.H i j*x j*y i := by
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [A.symm i j]
  ring

lemma affine_change (A : Form a) (x y : Vec a) :
    A.eval (x+y) = A.eval x + ∑ i, (A.grad x i*y i + (∑ j, A.H i j*y j)*y i/2) := by
  have hh := expand_diff A x y
  rw [commute A x y] at hh
  simp only [Form.eval,Form.grad,Pi.zero_apply,mul_zero,zero_div,zero_add,sum_const_zero,
    sum_add_distrib,add_mul,sum_mul] at hh ⊢
  linarith only [hh]

lemma rescale_eval (A : Form a) (u v x : Vec a) :
    (rescale A u v).eval x = A.eval (change u v x) := by
  change _ = A.eval (u + fun i => v i*x i)
  rw [affine_change]
  unfold Form.eval
  simp only [rescale]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_assoc, sum_mul, sum_mul]
  congr 2
  apply sum_congr rfl
  intro j _
  ring

lemma rescale_zero {A : Form a} (h : A.H = 0) (u v : Vec a) :
    (rescale A u v).H = 0 := by
  funext i j
  simp [rescale,h]

end DS
end FourTerm
