module

public import FourTermBound.DVFiberProduct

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

lemma pivot_sum (hA : A.det ≠ 0) (hf : Nodes f E a)
    (hw : A.mulVec w+B.mulVec x=z) :
    (∑ v ∈ box E 3, if A.mulVec v+B.mulVec x=z then prob f E v else 0) = prob f E w := by
  rw [sum_eq_single w,ite_eq_left hw]
  · intro v _ hv
    exact ite_eq_right fun hh => hv (cancel hA (add_right_cancel (hh.trans hw.symm)))
  intro hw'
  rw [ite_eq_left hw,prob,hf.out hw',zero_div]

lemma pivot_scale (hA : A.det ≠ 0) (hf : Nodes f E a) (hg : Nodes g D a)
    (hY : 0 < Y) (hw : A.mulVec w+B.mulVec x=z) :
    Y^Fintype.card α * prob f E w =
      (A.det.natAbs:ℝ) * kernel (rescale A E Y) (rescale B D Y) f (target Y z) (scaled D x) := by
  rw [kernel,to_solution hA hf.pos hg.pos hY hw,rescale_det,
    abs_div,abs_mul,abs_of_pos (prod_pos fun i _ => hf.pos i),
    abs_of_pos (pow_pos hY _),← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast,prob]
  have he := (prod_pos (s:=univ) fun i _ => hf.pos i).ne'
  have hn : (A.det.natAbs:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hA)
  field_simp

def integrand (M : Matrix α α ℝ) (N : Matrix α β ℝ)
    (f : α → ℝ → ℝ) (g : β → ℝ → ℝ) (y : α → ℝ) (t : β → ℝ) :=
  density g t * kernel M N f y t

lemma mixed_formula (M : Matrix α α ℝ) (N : Matrix α β ℝ)
    (f : α → ℝ → ℝ) (g : β → ℝ → ℝ) (D : β → ℝ) (y : α → ℝ) :
    mixed M N D f g y = (∑ x ∈ box D 3, integrand M N f g y (scaled D x))/(∏ i, D i) := by
  simp only [mixed,prob,integrand,div_eq_mul_inv,Finset.sum_mul]
  exact sum_congr rfl fun x _ => by ring

lemma raw_formula (hA : A.det ≠ 0) (hf : Nodes f E a) (hg : Nodes g D a) (hY : 0 < Y) :
    Y^Fintype.card α * raw A B E D f g z = (A.det.natAbs:ℝ) *
    ((∑ x ∈ allowedSet A B z D,
      integrand (rescale A E Y) (rescale B D Y) f g (target Y z) (scaled D x))/(∏ i, D i)) := by
  have hs : box D 3 ⊆ box D 4 := by
    intro x hx
    exact box_mem.mpr fun i => (box_mem.mp hx i).trans (by linarith only [hg.pos i])
  unfold raw
  rw [sum_subset hs (by
    intro x _ hx
    rw [prob,hg.out hx,zero_div,zero_mul]),allowedSet,sum_filter]
  rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum,Finset.mul_sum (a:=(A.det.natAbs:ℝ))]
  apply sum_congr rfl
  intro x hx
  split_ifs with he
  · obtain ⟨v,hv⟩ := allowed.mp he
    rw [pivot_sum hA hf hv,mul_left_comm,pivot_scale hA hf hg hY hv,prob,integrand]
    ring
  have h (v) : A.mulVec v+B.mulVec x ≠ z := fun hh => he (allowed.mpr ⟨v,hh⟩)
  simp [h]

end FiberSum
end FourTerm
