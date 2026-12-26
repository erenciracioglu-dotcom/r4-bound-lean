module

public import FourTermBound.DVFiberVariation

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

lemma Nodes.weigh (h : Nodes g D a) {F : (β → ℝ) → ℝ}
    (he : ∀ t, (∀ i, |t i| ≤ 3) → |F t| ≤ δ) :
    |∑ x ∈ box D 3, prob g D x * F (scaled D x)| ≤ δ := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ x ∈ box D 3, prob g D x * δ)
  · apply sum_le_sum
    intro x hx
    rw [abs_mul,abs_of_nonneg (h.nonneg_at x)]
    exact mul_le_mul_of_nonneg_left (he _ (h.on_support hx)) (h.nonneg_at _)
  rw [← sum_mul,h.total,one_mul]

lemma Minor.mixed_cap (h : Minor M a) (hf : Shape f a) (hg : Nodes g D a)
    (y : α → ℝ) : |mixed M N D f g y| ≤ exp (8*a) :=
  hg.weigh (F:=kernel M N f y) fun t _ => h.bound hf _ t

lemma Minor.mixed_lip (h : Minor M a) (hf : Shape f a) (hg : Nodes g D a)
    (hδ : 0 ≤ δ) (hy : ∀ i, |y i-y' i| ≤ δ) :
    |mixed M N D f g y-mixed M N D f g y'| ≤ exp (79*a)*δ := by
  simp only [mixed,← sum_sub_distrib,← mul_sub]
  exact hg.weigh (F:=fun t => kernel M N f y t-kernel M N f y' t)
    fun t _ => h.y_move hf hδ hy t

lemma Minor.mixed_delete (h : Minor M a) (hf : Shape f a) (hg : Nodes g D a)
    (hδ : 0 ≤ δ) (hn : ∀ i j, |N i j-N' i j| ≤ δ) (y : α → ℝ) :
    |mixed M N D f g y-mixed M N' D f g y| ≤ exp (79*a)*(Fintype.card β*(δ*3)) := by
  simp only [mixed,← sum_sub_distrib,← mul_sub]
  exact hg.weigh (F:=fun t => kernel M N f y t-kernel M N' f y t)
    fun t ht => h.delete hf hδ hn ht y

lemma Minor.approx (h : Minor (rescale A E Y) a) (hA : A.det ≠ 0)
    (hY : 0 < Y) (hf : Nodes f E a) (hg : Nodes g D a)
    (hn : ∀ i j, |rescale B D Y i j| ≤ exp a)
    (hd : ∀ i, (A.det.natAbs:ℝ) ≤ D i)
    (hδ : 0 ≤ δ) (hm : ∀ i, (A.det.natAbs:ℝ) ≤ δ*D i)
    (hz : z ∈ lattice A B) :
    |Y^Fintype.card α * raw A B E D f g z -
      (lattice A B).index * mixed (rescale A E Y) (rescale B D Y) D f g (target Y z)| ≤
      (lattice A B).index * (exp ((81+12*Fintype.card β)*a) * δ) := by
  rw [raw_formula hA hf hg hY,mixed_formula]
  apply (transport (F:=fun x => integrand (rescale A E Y) (rescale B D Y) f g
    (target Y z) (scaled D x)) hA hz hd
    (fun x hx => by rw [integrand,hg.out hx,zero_mul])
    (δ:=exp ((81+2*Fintype.card β)*a)*δ) (by positivity)
    (fun x _ v hv => h.integrand_move hf.toShape hg.toShape hn hδ
      (mesh_move hg.pos hm x v hv) _)).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hδ
  have he : 11 ≤ exp (10*a) := by linarith only [add_one_le_exp (10*a),h.low]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) he _) (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_add]
  exact le_of_eq (by ring_nf)

end FiberSum
end FourTerm
