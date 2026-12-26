module

public import FourTermBound.DVDFContractPair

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

lemma drop_product (h : ∀ i ∈ J, Sections μ (S i) (A i) M) (hM : 0 ≤ M) (hi : i ∈ J)
    (z : β → α) : (∏ i ∈ J, A i z) ≤ M * ∏ j ∈ J.erase i, A j z := by
  rw [← mul_prod_erase J (fun a => A a z) hi]
  exact mul_le_mul_of_nonneg_right ((h i hi).cap hM z)
    (prod_nonneg fun j hj => (h j (mem_erase.mp hj).2).pos z)

/-- The bound for any repetition pattern in the tensor moment. Every
variable occurs at least twice. Either sum one pair with Cauchy or use
the uniform bound to remove a tensor when all multiplicities are ≥ 3. -/
theorem contract {s : Finset β} {J : Finset γ} {S : γ → Finset β} {A : γ → (β → α) → ℝ}
    (h : ∀ i ∈ J, Sections μ (S i) (A i) M) (hM : 0 ≤ M)
    (hm : Many s J S) (z : β → α) :
    total μ s (fun w => ∏ i ∈ J, A i w) z ≤ M^J.card := by
  by_cases he : ∃ x ∈ s, Two x J S
  · obtain ⟨x,hx,ht⟩ := he
    have hh := contract (S:=fun i => (S i).erase x) (A:=shrink μ S A x) (fun i hi => (h i hi).shrink x) hM (hm.remove x) z
    apply le_trans _ hh
    have hi := inner μ (notMem_erase x s) (fun w => ∏ i ∈ J, A i w)
    rw [insert_erase hx] at hi
    rw [hi]
    exact mono μ _ (pair_product h ht) z
  by_cases hj : J.Nonempty
  · obtain ⟨i,hi⟩ := hj
    have hh := contract (J:=J.erase i) (S:=S) (A:=A) (fun j hj => h j (mem_erase.mp hj).2) hM (hm.drop he i) z
    apply (mono μ _ (drop_product h hM hi) z).trans
    rw [scale,← card_erase_add_one hi,pow_succ']
    exact mul_le_mul_of_nonneg_left hh hM
  have hs : s = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hj (let ⟨i,hi,_⟩ := hm x hx; ⟨i,hi⟩)
  simp [hs,empty,not_nonempty_iff_eq_empty.mp hj]
termination_by s.card + J.card
decreasing_by
  · exact Nat.add_lt_add_right (card_erase_lt_of_mem hx) _
  · exact Nat.add_lt_add_left (card_erase_lt_of_mem hi) _

end DF.Tensor
end FourTerm
