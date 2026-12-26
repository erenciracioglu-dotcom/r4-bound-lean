module

public import FourTermBound.DVDFMarginal
public import FourTermBound.DVDFRepeated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ : Type} {s t u : Finset β} {x y : β} {z : β → α}
  {f g : (β → α) → ℝ} {M : ℝ} {i j : γ} {J : Finset γ}

variable [DecidableEq β] {μ : β → Measure α}

variable {S : γ → Finset β} {A : γ → (β → α) → ℝ}

variable [DecidableEq γ]

open Function

lemma zero_total (μ : β → Measure α) (s : Finset β) (z : β → α) :
    total μ s (fun _ => 0) z = 0 := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty]
  | @insert x s hx ih => simp [outer μ hx,one,ih]

lemma singleton_cancel (hx : x ∈ s) (hi : i ∈ J)
    (hc : ∀ w, one μ x (A i) w = 0)
    (h : ∀ j ∈ J, j ≠ i → ∀ w a, A j (update w x a) = A j w) (z : β → α) :
    total μ s (fun w => ∏ j ∈ J, A j w) z = 0 := by
  have he : one μ x (fun w => ∏ j ∈ J, A j w) = fun _ => 0 := by
    ext w
    have ht (a) : ∏ j ∈ J.erase i, A j (update w x a) = ∏ j ∈ J.erase i, A j w :=
      prod_congr rfl fun j hj => h j (mem_erase.mp hj).2 (mem_erase.mp hj).1 _ _
    rw [← mul_zero (∏ j ∈ J.erase i, A j w),← hc w,one,one,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [← prod_erase_mul J (fun j => A j (update w x a)) hi,ht,mul_left_comm]
  have ht := inner μ (notMem_erase x s) (fun w => ∏ j ∈ J, A j w)
  rw [insert_erase hx,he] at ht
  rw [ht,zero_total]

lemma essential (hs : ∀ i ∈ J, S i ⊆ s)
    (hc : ∀ i ∈ J, ∀ x ∈ S i, ∀ w, one μ x (A i) w = 0)
    (h : ∀ i ∈ J, ∀ x, x ∉ S i → ∀ w a, A i (update w x a) = A i w)
    (hn : total μ s (fun w => ∏ j ∈ J, A j w) z ≠ 0)
    (hi : i ∈ J) (hx : x ∈ S i) : ∃ j ∈ J, j ≠ i ∧ x ∈ S j := by
  by_contra! he
  exact hn (singleton_cancel (hs i hi hx) hi (hc i hi _ hx) (fun j hj hne => h j hj x (he _ hj hne)) z)

end DF.Tensor
end FourTerm
