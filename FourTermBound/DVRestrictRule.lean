module

public import FourTermBound.DVFiniteLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace Rule
variable {α β : Type} (Q : Rule α) (R : Rule β)

def prod : Rule (α × β) where
  nodes := Q.nodes ×ˢ R.nodes
  weight u := Q.weight u.1 * R.weight u.2
  pos _ hu :=
    mul_nonneg (Q.pos _ (mem_product.mp hu).1) (R.pos _ (mem_product.mp hu).2)
  total := by
    rw [sum_product]
    apply le_trans _ Q.total
    apply sum_le_sum
    intro i hi
    dsimp only
    rw [← mul_sum]
    exact mul_le_of_le_one_right (Q.pos _ hi) R.total

lemma prod_apply (f : α → β → ℝ) :
    (Q.prod R).apply (fun u => f u.1 u.2) = Q.apply (fun i => R.apply (f i)) := by
  simp only [apply,prod,sum_product,mul_sum,mul_assoc]

variable (P : α → Prop) [DecidablePred P]

def restrict : Rule {i // P i} where
  nodes := (Q.nodes.filter P).subtype P
  weight i := Q.weight i.val
  pos i hi := Q.pos _ (mem_filter.mp (mem_subtype.mp hi)).1
  total := by
    rw [sum_subtype_eq_sum_filter]
    apply le_trans _ Q.total
    apply sum_le_sum_of_subset_of_nonneg
    · exact fun i hi => (mem_filter.mp (mem_filter.mp hi).1).1
    · exact fun i hi _ => Q.pos i hi

lemma restrict_apply (f : α → ℝ) :
    (Q.restrict P).apply (fun i => f i.val) =
      Q.apply (fun i => if P i then f i else 0) := by
  simp only [apply,restrict,mul_ite,mul_zero]
  rw [sum_subtype_eq_sum_filter (f:=fun i => Q.weight i * f i),← sum_filter]
  simp [filter_filter]

lemma sum_error (f g : α → ℝ) (h : ∀ i ∈ Q.nodes, |f i| ≤ g i) :
    |Q.apply f| ≤ Q.apply g := by
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (Q.pos i hi)]
  exact mul_le_mul_of_nonneg_left (h i hi) (Q.pos i hi)

lemma restriction_error (f g : α → ℝ) (h : ∀ i ∈ Q.nodes, 0 ≤ g i)
    (h' : ∀ i ∈ Q.nodes, ¬ P i → |f i| ≤ g i) :
    |Q.apply f - (Q.restrict P).apply (fun i => f i.val)| ≤ Q.apply g := by
  rw [restrict_apply,← sub]
  apply sum_error
  intro i hi
  split
  · simpa using h i hi
  · next hn => simpa using h' i hi hn

end Rule
end FourTerm
