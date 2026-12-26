module

public import FourTermBound.DVFiberKernel
public import FourTermBound.DVFiberAtom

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

lemma Minor.t_move (h : Minor M a) (hf : Shape f a)
    (hn : ∀ i j, |N i j| ≤ exp a) (hδ : 0 ≤ δ)
    (ht : ∀ i, |t i-t' i| ≤ δ) (y : α → ℝ) :
    |kernel M N f y t-kernel M N f y t'| ≤ exp ((80+Fintype.card β)*a)*δ := by
  have hh (i) : |(y-N.mulVec t) i-(y-N.mulVec t') i| ≤ Fintype.card β*exp a*δ := by
    rw [Pi.sub_apply,Pi.sub_apply,sub_sub_sub_cancel_left,abs_sub_comm]
    exact vec_move hn hδ ht i
  apply (h.change hf (by positivity) hh).trans
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (count_exp _ h.low) (exp_pos a).le) hδ) (exp_pos _).le)
  rw [← mul_assoc (exp _) _ δ,← exp_add,← exp_add]
  exact le_of_eq (by ring_nf)

lemma Minor.integrand_move (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hn : ∀ i j, |N i j| ≤ exp a) (hδ : 0 ≤ δ)
    (ht : ∀ i, |t i-t' i| ≤ δ) (y : α → ℝ) :
    |integrand M N f g y t-integrand M N f g y t'| ≤
      exp ((81+2*Fintype.card β)*a)*δ := by
  rw [show integrand M N f g y t-integrand M N f g y t' =
    (density g t-density g t') * kernel M N f y t +
      density g t' * (kernel M N f y t-kernel M N f y t') by unfold integrand; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (hg.move h.low hδ ht) (h.bound hf y t)
    (abs_nonneg _) (by positivity)) (mul_le_mul (hg.bound t') (h.t_move hf hn hδ ht y)
    (abs_nonneg _) (exp_pos _).le)).trans
  rw [mul_right_comm _ δ,← mul_assoc (exp _) (exp _) δ,← add_mul,← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_right _ hδ
  have h₁ : 2*Fintype.card β*a+8*a ≤ Fintype.card β*a+(80+Fintype.card β)*a := by
    linarith only [h.low]
  apply (add_le_add_left (exp_monotone h₁) _).trans
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp a,h.low] : 2 ≤ exp a)
    (exp_pos _).le).trans
  rw [← exp_add]
  exact le_of_eq (by ring_nf)

omit [Fintype β] in
lemma mesh_move (hD : ∀ i, 0 < D i) (hd : ∀ i, (A.det.natAbs:ℝ) ≤ δ*D i)
    (x v : β → ℤ) (hv : ∀ i, |(v i:ℝ)| ≤ A.det.natAbs) (i : β) :
    |scaled D x i-scaled D (x+v) i| ≤ δ := by
  rw [scaled,scaled,Pi.add_apply,Int.cast_add,← sub_div,sub_add_cancel_left,
    abs_div,abs_neg,abs_of_pos (hD i),div_le_iff₀ (hD i)]
  exact (hv i).trans (hd i)

end FiberSum
end FourTerm
