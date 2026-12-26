module

public import FourTermBound.DVRestrictRule

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule

variable {α β : Type} {Q : Rule α} {s : Finset β} {P R : α → Prop}

def prob (Q : Rule α) (P : α → Prop) := Q.apply (fun i => if P i then 1 else 0)

theorem prob_mono (h : ∀ i ∈ Q.nodes, P i → R i) : Q.prob P ≤ Q.prob R := by
  apply Q.mono
  intro i hi
  by_cases he : P i
  · simp [he,h i hi he]
  simp only [he,ite_false]
  split <;> norm_num

lemma prob_nn (Q : Rule α) (P : α → Prop) : 0 ≤ Q.prob P :=
  Q.nonneg (fun _ _ => by split <;> norm_num)

lemma prob_le (Q : Rule α) (P : α → Prop) : Q.prob P ≤ 1 :=
  Q.cap zero_le_one (fun _ _ => by split <;> norm_num)

lemma discard (Q : Rule α) (P R : α → Prop) :
    Q.prob P - Q.prob R ≤ Q.prob (fun i => P i ∧ ¬ R i) := by
  rw [prob,prob,← Q.sub]
  apply Q.mono
  intro i _
  by_cases h : P i <;> by_cases g : R i <;> simp [h,g]

lemma apply_sum (Q : Rule α) (s : Finset β) (f : β → α → ℝ) :
    Q.apply (fun i => ∑ j ∈ s, f j i) = ∑ j ∈ s, Q.apply (f j) := by
  simp only [apply,mul_sum]
  rw [sum_comm]

theorem union_bound (A : β → α → Prop) (h : ∀ i ∈ Q.nodes, P i → ∃ j ∈ s, A j i) :
    Q.prob P ≤ ∑ j ∈ s, Q.prob (A j) := by
  simp only [prob]
  rw [← apply_sum]
  apply Q.mono
  intro i hi
  by_cases hp : P i
  · obtain ⟨j,hj,he⟩ := h i hi hp
    rw [ite_eq_left hp]
    apply le_trans _ (single_le_sum (f:=fun j => if A j i then (1:ℝ) else 0)
      (fun _ _ => by split <;> norm_num) hj)
    simp [he]
  rw [ite_eq_right hp]
  apply sum_nonneg
  intro j _
  split <;> norm_num

theorem pigeonhole (A : β → α → Prop) (h : ∀ i ∈ Q.nodes, P i → ∃ j ∈ s, A j i)
    {u : ℝ} (hm : (s.card:ℝ)*u < Q.prob P) : ∃ j ∈ s, u < Q.prob (A j) := by
  by_contra! hf
  have he := (union_bound A h).trans (sum_le_sum hf)
  rw [sum_const,nsmul_eq_mul] at he
  exact hm.not_ge he

end Rule
end FourTerm
