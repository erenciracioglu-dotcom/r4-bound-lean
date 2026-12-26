module

public import FourTermBound.DVRandomClose

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule

variable {α β : Type} (Q : Rule α) {e : ℝ}

lemma prob_filter (R : α → Prop) :
    Q.prob R = ∑ x ∈ Q.nodes.filter R, Q.weight x := by
  simp only [prob,apply,mul_ite,mul_one,mul_zero,sum_filter]

lemma transport_prob (σ : α → α) (hi : Function.Injective σ)
    (hw : ∀ x ∈ Q.nodes, σ x ∈ Q.nodes → Q.weight x ≤ Q.weight (σ x))
    (D R : α → Prop) (h : ∀ x, D x → σ x ∈ Q.nodes ∧ R (σ x)) :
    Q.prob D ≤ Q.prob R := by
  rw [prob_filter,prob_filter]
  apply sum_le_sum_of_injOn σ hi.injOn
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact mem_filter.mpr (h x (mem_filter.mp hx).2)
  · intro x hx
    obtain ⟨hx,hh⟩ := mem_filter.mp hx
    exact hw x hx (h x hh).1
  · exact fun y hy _ => Q.pos y (mem_filter.mp hy).1

theorem move_cost (σ : α → α) (hi : Function.Injective σ)
    (hw : ∀ x ∈ Q.nodes, σ x ∈ Q.nodes → Q.weight x ≤ Q.weight (σ x))
    (he : Q.prob (fun x => σ x ∉ Q.nodes) ≤ e) (R : α → Prop) :
    Q.prob (fun x => R (σ x)) ≤ Q.prob R + e := by
  let S : α → Prop := fun x => R (σ x)
  let B : α → Prop := fun x => σ x ∉ Q.nodes
  let D : α → Prop := fun x => S x ∧ ¬ B x
  have h := Q.transport_prob σ hi hw D R (fun _ h => ⟨not_not.mp h.2,h.1⟩)
  exact (sub_le_iff_le_add.mp ((Q.discard S B).trans h)).trans (add_le_add le_rfl he)

variable [AddGroup β] [Fintype β]

theorem shifted (F : α → β) (h : ∀ v : β, ∀ R : β → Prop,
    Q.prob (fun i => R (F i + v)) ≤ Q.prob (fun i => R (F i)) + e) :
    DQ.Random.Close Q F e := by
  intro R
  let g (i : α) (v : β) : ℝ := if R (F i-v) then 1 else 0
  have hx (v : β) :
      Q.prob (fun i => R (F i)) ≤ Q.apply (fun i => g i v) + e := by
    simpa only [add_sub_cancel_right,prob,g] using h v (fun y => R (y-v))
  have hy (i : α) : avg univ (g i) = (flat β).prob R := by
    rw [prob,flat_eq,avg,avg]
    exact congrArg (fun t : ℝ => t / (univ (α:=β)).card)
      (Fintype.sum_equiv (Equiv.subLeft (F i)) (g i) (fun y => if R y then 1 else 0) (fun _ => rfl))
  have ha := avg.mono (s:=univ) (fun v _ => hx v)
  rw [avg.const univ_nonempty,avg.add,avg.const univ_nonempty,← Q.avg_comm _ (fun v i => g i v)] at ha
  change _ ≤ Q.apply (fun i => avg univ (g i)) + e at ha
  simp_rw [hy] at ha
  exact ha.trans (add_le_add (Q.cap ((flat β).prob_nn R) (fun _ _ => le_rfl)) le_rfl)

end Rule
end FourTerm
