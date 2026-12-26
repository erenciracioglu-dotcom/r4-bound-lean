module

public import FourTermBound.DVFiberInverse
public import FourTermBound.DVFiberLipschitz

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

omit [Fintype α] [DecidableEq α] in
lemma vec_move (h : ∀ i j, |N i j| ≤ exp a) (_hδ : 0 ≤ δ)
    (ht : ∀ j, |t j-t' j| ≤ δ) (i : α) :
    |N.mulVec t i-N.mulVec t' i| ≤ Fintype.card β*exp a*δ := by
  rw [← Pi.sub_apply,← Matrix.mulVec_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (j : β) (_ : j ∈ univ) : |N i j*(t-t') j| ≤ exp a*δ := by
    rw [abs_mul,Pi.sub_apply]
    exact mul_le_mul (h i j) (ht j) (abs_nonneg _) (exp_pos _).le
  apply (sum_le_sum he).trans_eq
  rw [sum_const,nsmul_eq_mul,card_univ,mul_assoc]

lemma Minor.size_cost (h : Minor M a) :
    (Fintype.card α:ℝ)*a ≤ 7*a :=
  mul_le_mul_of_nonneg_right (by exact_mod_cast h.size) (by linarith only [h.low])

lemma Minor.solve_move (h : Minor M a) (hδ : 0 ≤ δ)
    (ht : ∀ i, |(y-N.mulVec t) i-(y'-N'.mulVec t') i| ≤ δ) (i : α) :
    |solve M N y t i-solve M N' y' t' i| ≤ exp (64*a)*δ := by
  apply (vec_move h.inverse hδ ht i).trans
  apply mul_le_mul_of_nonneg_right _ hδ
  apply (mul_le_mul_of_nonneg_right (count_exp _ h.low) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h.size_cost]

lemma Minor.bound (h : Minor M a) (hf : Shape f a) (y : α → ℝ) (t : β → ℝ) :
    |kernel M N f y t| ≤ exp (8*a) := by
  rw [kernel,abs_div,abs_abs,div_eq_mul_inv]
  apply (mul_le_mul (hf.bound _) h.jac (inv_nonneg.mpr (abs_nonneg _)) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h.size_cost]

lemma Minor.change (h : Minor M a) (hf : Shape f a) (hδ : 0 ≤ δ)
    (ht : ∀ i, |(y-N.mulVec t) i-(y'-N'.mulVec t') i| ≤ δ) :
    |kernel M N f y t-kernel M N' f y' t'| ≤ exp (79*a)*δ := by
  rw [kernel,kernel,← sub_div,abs_div,abs_abs,div_eq_mul_inv]
  have hl := hf.move h.low (by positivity) (h.solve_move hδ ht)
  apply (mul_le_mul hl h.jac (inv_nonneg.mpr (abs_nonneg _)) (by positivity)).trans
  rw [← mul_assoc,mul_right_comm _ δ]
  apply mul_le_mul_of_nonneg_right _ hδ
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.size_cost]

lemma Minor.y_move (h : Minor M a) (hf : Shape f a) (hδ : 0 ≤ δ)
    (hy : ∀ i, |y i-y' i| ≤ δ) (t : β → ℝ) :
    |kernel M N f y t-kernel M N f y' t| ≤ exp (79*a)*δ :=
  h.change hf hδ fun i => by simpa using hy i

lemma Minor.delete (h : Minor M a) (hf : Shape f a) (hδ : 0 ≤ δ)
    (hn : ∀ i j, |N i j-N' i j| ≤ δ) (ht : ∀ i, |t i| ≤ 3) (y : α → ℝ) :
    |kernel M N f y t-kernel M N' f y t| ≤ exp (79*a)*(Fintype.card β*(δ*3)) := by
  apply h.change hf (by positivity)
  intro i
  simp only [Pi.sub_apply,sub_sub_sub_cancel_left]
  rw [abs_sub_comm,← Pi.sub_apply,← Matrix.sub_mulVec]
  apply (abs_sum_le_sum_abs _ _).trans
  have he (j : β) (_ : j ∈ univ) : |(N-N') i j*t j| ≤ δ*3 := by
    rw [abs_mul,Matrix.sub_apply]
    exact mul_le_mul (hn i j) (ht j) (abs_nonneg _) hδ
  simpa only [sum_const,nsmul_eq_mul,card_univ] using sum_le_sum he

end FiberSum
end FourTerm
