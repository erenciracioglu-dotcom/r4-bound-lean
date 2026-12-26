module

public import FourTermBound.DVFiberContinuous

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

open MeasureTheory
variable {F : (β → ℝ) → ℝ}

lemma Minor.output_cap (h : Minor M a) (hf : Shape f a) (hg : Shape g a) (hn : Normalized g)
    (y : α → ℝ) : |output M N f g y| ≤ exp (8*a) :=
  hg.weigh (F:=kernel M N f y) hn fun t _ => h.bound hf _ t

lemma output_sub (hf : Shape f a) (hg : Shape g a) :
    output M N f g y - output M N' f g y' =
      ∫ t, density g t * (kernel M N f y t-kernel M N' f y' t) := by
  rw [output,output,← integral_sub (integrand_int hf hg _ _ _) (integrand_int hf hg _ _ _)]
  simp only [integrand,mul_sub]

lemma Minor.output_lip (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hn : Normalized g) (hδ : 0 ≤ δ) (hy : ∀ i, |y i-y' i| ≤ δ) :
    |output M N f g y-output M N f g y'| ≤ exp (79*a)*δ := by
  rw [output_sub hf hg]
  exact hg.weigh hn fun t _ => h.y_move hf hδ hy t

lemma Minor.output_delete (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hp : Normalized g) (hδ : 0 ≤ δ) (hn : ∀ i j, |N i j-N' i j| ≤ δ) (y : α → ℝ) :
    |output M N f g y-output M N' f g y| ≤ exp (79*a)*(Fintype.card β*(δ*3)) := by
  rw [output_sub hf hg]
  exact hg.weigh hp fun t ht => h.delete hf hδ hn ht y

lemma Minor.mesh (h : Minor M a) (hf : Shape f a) (hg : Shape g a)
    (hn : ∀ i j, |N i j| ≤ exp a)
    (hd : ∀ i, 1 ≤ D i) (hδ : 0 ≤ δ) (hm : ∀ i, 1 ≤ δ*D i) (y : α → ℝ) :
    |mixed M N D f g y-output M N f g y| ≤ exp ((81+12*Fintype.card β)*a)*δ := by
  have hp (i) : 0 < D i := zero_lt_one.trans_le (hd i)
  have ht (t) (he : integrand M N f g y t ≠ 0) : ∀ i, |t i| ≤ 3 :=
    hg.support t (left_ne_zero_of_mul he)
  have hs (x) (t) (hc : t ∈ cell D x) (i) : |scaled D x i-t i| ≤ δ := by
    apply (cell_close hp hc i).trans
    rw [← one_div,div_le_iff₀ (hp i)]
    exact hm i
  rw [mixed_formula,output]
  apply (mesh_error hd ht (integrand_int hf hg _ _ _) (δ:=exp ((81+2*Fintype.card β)*a)*δ)
    (by positivity) (fun x t hc => h.integrand_move hf hg hn hδ (hs x t hc) y)).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  have he : 11 ≤ exp (10*a) := by linarith only [add_one_le_exp (10*a),h.low]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (by ring_nf)

end FiberSum
end FourTerm
