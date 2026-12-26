module

public import FourTermBound.DVFormsInt

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

abbrev Polynomial (m s n : ℕ) := Quadric (Args m s n)
def top (Q : Polynomial m s n) : Form m := fun i j => Q.q (.inl i) (.inl j)
def grad (Q : Polynomial m s n) (r : Pt m) (u : Pt s) (v : Pt n) : Pt m :=
  fun i => Q.base.l (.inl i) + ∑ t, Q.hessian (.inl i) t * args r u v t

lemma eval_difference {α : Type} [Fintype α] (Q : Quadric α) (x y : α → ℤ) :
    Q.eval (x+y) = Q.eval x + (∑ i, y i * (Q.base.l i + ∑ j, Q.hessian i j * x j))
      + ∑ i, ∑ j, Q.q i j * y i * y j := by
  have h (i j : α) : Q.q i j * (x i + y i) * (x j + y j) =
      Q.q i j * x i * x j + y i * (Q.q i j * x j) + y j * (Q.q i j * x i) +
        Q.q i j * y i * y j := by ring
  have hm : (∑ i, ∑ j, y j * (Q.q i j * x i)) = ∑ i, ∑ j, y i * (Q.q j i * x j) := sum_comm
  simp only [Quadric.eval,Line.eval,Pi.add_apply,h]
  simp only [Quadric.hessian,add_mul,mul_add,mul_sum,
    sum_add_distrib,hm,mul_comm (Q.base.l _) (y _)]
  ring

lemma eval_step (Q : Polynomial m s n) (r y : Pt m) (u : Pt s) (v : Pt n) :
    Q.eval (args (r+y) u v) =
      Q.eval (args r u v) + pairing y (grad Q r u v) + value (top Q) y := by
  have h : args (r+y) u v = args r u v + args y 0 0 := by
    funext i
    rcases i with i|i|i <;> simp [args]
  rw [h,eval_difference]
  simp only [Fintype.sum_sum_type,args,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
    zero_mul,mul_zero,sum_const_zero,add_zero,pairing,grad,value,linear,top,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma grad_step (Q : Polynomial m s n) (r y : Pt m) (u : Pt s) (v : Pt n) :
    grad Q (r+y) u v = grad Q r u v + linear (symm (top Q)) y := by
  ext i
  simp only [grad,Fintype.sum_sum_type,args,Sum.elim_inl,Sum.elim_inr,Pi.add_apply,
    linear,top,symm,Quadric.hessian,mul_add,sum_add_distrib]
  ring

lemma grad_match (Q : Polynomial m s n) {x y : Pt m} (u : Pt s) (v : Pt n) (h : Matches q x y) :
    Matches q (grad Q x u v) (grad Q y u v) := by
  intro i
  exact mod_add (by simp) (mod_sum fun t => mod_mul (by simp)
    (args_mod h (Matches.same _ _) (Matches.same _ _) t))

end CY
end FourTerm
