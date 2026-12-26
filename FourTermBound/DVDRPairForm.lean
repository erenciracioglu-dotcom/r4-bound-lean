module

public import FourTermBound.DVDRPairs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ}

namespace Pairs
variable (D : Pairs a l m κ)

def onePair (i : Fin a) (j : Fin l) : Form m where
  c := 0
  l k := D.linear i j * basis (D.col i j) k + D.shift i j * basis (D.row i j) k
  H k s := D.coeff i j * (basis (D.row i j) k * basis (D.col i j) s +
    basis (D.col i j) k * basis (D.row i j) s)
  symm k s := by ring

lemma one_eval (i : Fin a) (j : Fin l) (x : Vec m) :
    (D.onePair i j).eval x =
    D.linear i j*x (D.col i j) + D.slope x i j*x (D.row i j) := by
  simp only [onePair,Form.eval,mul_add,add_mul,sum_add_distrib,basis,
    mul_ite,ite_mul,zero_mul,mul_zero,mul_one,sum_ite_eq,mem_univ,ite_true,
    ← sum_div]
  unfold slope
  ring

def forms (i : Fin a) : Form m where
  c := D.c i
  l k := ∑ j, (D.onePair i j).l k
  H k s := ∑ j, (D.onePair i j).H k s
  symm k s := sum_congr rfl fun j _ => (D.onePair i j).symm k s

lemma form_eval (i : Fin a) (x : Vec m) :
    (D.forms i).eval x = D.c i + ∑ j, (D.onePair i j).eval x := by
  have hz (j : Fin l) : (D.onePair i j).c = 0 := rfl
  simp only [Form.eval,forms,hz,zero_add,sum_mul]
  have he (k : Fin m) : (∑ s, ∑ j, (D.onePair i j).H k s * x s * x k) =
      ∑ j, ∑ s, (D.onePair i j).H k s * x s * x k := sum_comm
  simp_rw [he]
  simp_rw [sum_div,← sum_add_distrib]
  rw [sum_comm]

lemma values_forms : D.out = values D.forms := by
  ext x i
  simp only [values,D.form_eval,D.one_eval,out]

end Pairs
end DR
end FourTerm
