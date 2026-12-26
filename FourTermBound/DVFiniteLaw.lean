module

public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


/-- A finite nonnegative quadrature rule. Subprobability permits discarding
an exceptional set without renormalizing the remaining weights. -/
structure Rule (α : Type) where
  nodes : Finset α
  weight : α → ℝ
  pos : ∀ i ∈ nodes, 0 ≤ weight i
  total : ∑ i ∈ nodes, weight i ≤ 1

namespace Rule
variable {α β : Type} (Q : Rule α) {f g : α → ℝ} {x y : ℝ}

def apply (f : α → ℝ) := ∑ i ∈ Q.nodes, Q.weight i * f i

lemma mono (h : ∀ i ∈ Q.nodes, f i ≤ g i) : Q.apply f ≤ Q.apply g :=
  sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (Q.pos i hi))

lemma nonneg (h : ∀ i ∈ Q.nodes, 0 ≤ f i) : 0 ≤ Q.apply f :=
  sum_nonneg fun i hi => mul_nonneg (Q.pos i hi) (h i hi)

lemma cap (hx : 0 ≤ x) (h : ∀ i ∈ Q.nodes, f i ≤ x) : Q.apply f ≤ x := by
  apply (Q.mono h).trans
  rw [apply,← sum_mul]
  exact mul_le_of_le_one_left hx Q.total

lemma select (hx : 0 ≤ x) (h : x < Q.apply f) : ∃ i ∈ Q.nodes, x < f i := by
  by_contra! he
  exact (not_le_of_gt h) (Q.cap hx he)

lemma weighted_select {p : α → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : ∀ i ∈ Q.nodes, 0 ≤ p i ∧ p i ≤ y)
    (h : y*x < Q.apply (fun i => p i * f i)) :
    ∃ i ∈ Q.nodes, x < f i := by
  obtain ⟨i,hi,he⟩ := Q.select (mul_nonneg hy hx) h
  exact ⟨i,hi,lt_of_not_ge fun hu => he.not_ge
    ((mul_le_mul_of_nonneg_left hu (hp i hi).1).trans (mul_le_mul_of_nonneg_right (hp i hi).2 hx))⟩

lemma congr (h : ∀ i ∈ Q.nodes, f i = g i) : Q.apply f = Q.apply g :=
  sum_congr rfl fun i hi => congrArg _ (h i hi)

lemma add (f g : α → ℝ) : Q.apply (fun i => f i+g i) = Q.apply f + Q.apply g := by
  simp only [apply,mul_add,sum_add_distrib]

lemma sub (f g : α → ℝ) : Q.apply (fun i => f i-g i) = Q.apply f - Q.apply g := by
  simp only [apply,mul_sub,sum_sub_distrib]

lemma mul (f : α → ℝ) (x : ℝ) : Q.apply (fun i => x*f i) = x*Q.apply f := by
  simp only [apply,mul_sum]
  exact sum_congr rfl fun i _ => mul_left_comm _ _ _

lemma avg_comm (s : Finset β) (f : β → α → ℝ) :
    Q.apply (fun i => avg s (fun j => f j i)) = avg s (fun j => Q.apply (f j)) := by
  unfold apply
  simp_rw [← avg.mul]
  rw [avg.commute_sum]

lemma close (hx : 0 ≤ x) (h : ∀ i ∈ Q.nodes, |f i - g i| ≤ x) :
    |Q.apply f - Q.apply g| ≤ x := by
  rw [← sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have he := Q.cap (f:=fun i => |f i-g i|) hx h
  apply le_trans _ he
  apply sum_le_sum
  intro i hi
  rw [abs_mul,abs_of_nonneg (Q.pos i hi)]

end Rule
end FourTerm
