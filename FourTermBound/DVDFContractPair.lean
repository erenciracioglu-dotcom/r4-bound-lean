module

public import FourTermBound.DVDFRepeated
public import FourTermBound.DVDFSection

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

def shrink (μ : β → Measure α) (S : γ → Finset β)
    (A : γ → (β → α) → ℝ) (x : β) (i : γ) :=
  if x ∈ S i then collapse μ x (A i) else A i

lemma Sections.shrink (h : Sections μ (S i) (A i) M) (x : β) :
    Sections μ ((S i).erase x) (Tensor.shrink μ S A x i) M := by
  unfold Tensor.shrink
  split
  · exact h.reduce ‹_›
  rw [erase_eq_of_notMem ‹_›]
  exact h

lemma pair_product (h : ∀ i ∈ J, Sections μ (S i) (A i) M) (ht : Two x J S) (z : β → α) :
    one μ x (fun w => ∏ i ∈ J, A i w) z ≤ ∏ i ∈ J, shrink μ S A x i z := by
  obtain ⟨i,hi,j,hj,he,hu,hv,hk⟩ := ht
  let K := (J.erase i).erase j
  have rest (a) (ha : a ∈ K) : a ∈ J ∧ x ∉ S a := by
    obtain ⟨h₁,h'⟩ := mem_erase.mp ha
    obtain ⟨h₂,h₃⟩ := mem_erase.mp h'
    exact ⟨h₃,fun h₄ => (hk a h₃ h₄).elim h₂ h₁⟩
  have hr (y) : ∏ a ∈ K, A a (Function.update z x y) = ∏ a ∈ K, A a z :=
    prod_congr rfl fun a ha => (h a (rest a ha).1).skip x (rest a ha).2 _ _
  have hs : ∏ a ∈ K, shrink μ S A x a z = ∏ a ∈ K, A a z :=
    prod_congr rfl fun a ha => by rw [shrink,ite_eq_right (rest a ha).2]
  have hp : 0 ≤ ∏ a ∈ K, A a z := prod_nonneg fun a ha => (h _ (rest a ha).1).pos _
  rw [extract hi hj he,hs,shrink,shrink,ite_eq_left hu,ite_eq_left hv]
  apply le_trans _ (mul_le_mul_of_nonneg_left (pair μ x (A i) (A j) z) hp)
  unfold one
  rw [mul_sum]
  apply le_of_eq
  exact sum_congr rfl fun a _ => by dsimp only; rw [extract hi hj he,hr,mul_left_comm]

end DF.Tensor
end FourTerm
