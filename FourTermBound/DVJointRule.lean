module

public import FourTermBound.DVRestrictRule
public import FourTermBound.DVRandomLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Rule
variable {α β κ : Type} (Q : Rule α)

def chargeAt (x : α) := if x ∈ Q.nodes then Q.weight x else 0

lemma charge_nn (x : α) : 0 ≤ Q.chargeAt x := by
  unfold chargeAt
  split
  next h => exact Q.pos _ h
  exact le_rfl

lemma charge_apply (g : α → ℝ) :
    ∑' x, Q.chargeAt x * g x = Q.apply g := by
  rw [tsum_eq_sum (s:=Q.nodes),apply]
  · exact sum_congr rfl fun i hi => by rw [chargeAt,ite_eq_left hi]
  intro i hi
  rw [chargeAt,ite_eq_right hi,zero_mul]

def projected (F : α → κ) : Rule κ where
  nodes := Q.nodes.image F
  weight y := Q.prob (fun x => F x = y)
  pos _ _ := Q.prob_nn _
  total := by
    simp only [prob,apply]
    rw [sum_comm]
    apply le_trans _ Q.total
    apply sum_le_sum
    intro x hx
    simp [mul_ite,mem_image_of_mem F hx]

lemma projected_apply (F : α → κ) (g : κ → ℝ) :
    (Q.projected F).apply g = Q.apply (fun x => g (F x)) := by
  simp only [projected,prob,apply,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp [mul_ite,ite_mul,mem_image_of_mem F hx]

variable [Fintype β] [Nonempty β]
def joint (F : α → β → κ) : Rule κ := (Q.prod (flat β)).projected (Function.uncurry F)

theorem joint_apply (F : α → β → κ) (g : κ → ℝ) :
    (Q.joint F).apply g = Q.apply (fun x => avg univ (fun y => g (F x y))) := by
  rw [joint,projected_apply]
  simp_rw [← flat_eq]
  exact prod_apply Q (flat β) (fun x y => g (F x y))

end Rule
end FourTerm
