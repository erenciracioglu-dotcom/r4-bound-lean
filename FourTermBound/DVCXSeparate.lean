module

public import FourTermBound.DVCXHessian

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace CX.Form
variable {m n : ℕ} (A : Form (m+n))

def front : Form m where
  c := A.c
  l i := A.l (Fin.castAdd n i)
  H i j := A.H (Fin.castAdd n i) (Fin.castAdd n j)
  symm _ _ := A.symm _ _

def back : Form n where
  c := 0
  l i := A.l (Fin.natAdd m i)
  H i j := A.H (Fin.natAdd m i) (Fin.natAdd m j)
  symm _ _ := A.symm _ _

def mixed (j : Fin n) : Form m where
  c := 0
  l i := A.H (Fin.natAdd m j) (Fin.castAdd n i)
  H := 0
  symm _ _ := rfl

lemma mixed_eval (j : Fin n) (x : Vec m) :
    (A.mixed j).eval x = ∑ i, A.H (Fin.natAdd m j) (Fin.castAdd n i) * x i := by
  simp [mixed,eval]

lemma mix_sum (x : Vec m) (y : Vec n) :
    (∑ i, (∑ j, A.H (Fin.castAdd n i) (Fin.natAdd m j)*y j)*x i) =
      ∑ j, (∑ i, A.H (Fin.natAdd m j) (Fin.castAdd n i)*x i)*y j := by
  simp only [sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  rw [A.symm]
  ring

lemma separate (x : Vec m) (y : Vec n) :
    A.eval (Fin.append x y) =
      A.front.eval x + A.back.eval y + ∑ j, (A.mixed j).eval x * y j := by
  simp only [mixed_eval]
  simp only [eval,Fin.sum_univ_add,Fin.append_left,Fin.append_right,front,back,
    add_mul,add_div,sum_add_distrib,← sum_div]
  rw [A.mix_sum]
  ring

lemma affine_front (h : A.H = 0) : A.front.H = 0 := by
  ext i j
  simp [front,h]

lemma separate_affine (h : A.H = 0) (x : Vec m) (y : Vec n) :
    A.eval (Fin.append x y) = A.front.eval x + A.back.eval y := by
  simp [A.separate,mixed_eval,h]

end CX.Form
end FourTerm
