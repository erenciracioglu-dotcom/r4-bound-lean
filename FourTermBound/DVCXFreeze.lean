module

public import FourTermBound.DVCXSeparate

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

def freeze (y : Vec n) : Form m where
  c := A.front.c + A.back.eval y
  l i := A.front.l i + ∑ j, (A.mixed j).l i * y j
  H := A.front.H
  symm := A.front.symm

lemma freeze_eval (x : Vec m) (y : Vec n) : (A.freeze y).eval x = A.eval (Fin.append x y) := by
  rw [A.separate]
  simp only [mixed_eval]
  change (A.freeze y).eval x = A.front.eval x + A.back.eval y +
    ∑ j, (∑ i, (A.mixed j).l i * x i) * y j
  simp only [freeze,eval,add_mul,sum_mul,sum_add_distrib]
  have he : (∑ i, ∑ j, (A.mixed j).l i * y j * x i) =
      ∑ j, ∑ i, (A.mixed j).l i * x i * y j := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring
  rw [he]
  ring

end CX.Form
end FourTerm
