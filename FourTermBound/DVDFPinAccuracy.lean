module

public import FourTermBound.DVDFPin

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

namespace Peel
variable {u : Finset β} {w y z : β → α} {x : Ω} {r j : ℕ} {B M : ℝ}

variable [Fintype β] {f : (β → α) → ℝ}

omit [Fintype β] [DecidableEq β] in
lemma invalid (h : ¬∀ i ∈ t, w i ∈ (μ i).atoms) (X : Ω → β → α) (x : Ω) :
    cylinder μ X t w x = 0 := by
  push Not at h
  obtain ⟨i,hi,hh⟩ := h
  exact prod_eq_zero hi (by simp [spike,hh])

omit [Fintype β] in
lemma Piece.valid (h : Piece μ ν X s B a t w) : ∀ i ∈ t, w i ∈ (μ i).atoms := by
  by_contra hn
  have he := h.large
  simp only [exact_amount,mass,invalid hn,mul_zero,sum_const_zero] at he
  exact (exp_pos _).not_ge he.le

omit [Fintype β] [DecidableEq β] in
lemma cylinder_bound (hc : 0 ≤ C) (h : ∀ i, ∀ b ∈ (μ i).atoms, ((μ i).mass b)⁻¹ ≤ C)
    (X : Ω → β → α) (t : Finset β) (w : β → α) (x : Ω) :
    |cylinder μ X t w x| ≤ C^t.card := by
  rw [cylinder,abs_prod]
  apply (prod_le_prod₀ (g:=fun _ => C) (fun _ _ => abs_nonneg _) ?_).trans_eq (prod_const C)
  intro i _
  rw [abs_of_nonneg (spike_pos _ _ _)]
  unfold spike
  split
  · exact h _ _ ‹_ ∧ _›.1
  exact hc

lemma conditioned (hc : 0 ≤ C) (h : ∀ i, ∀ b ∈ (μ i).atoms, ((μ i).mass b)⁻¹ ≤ C)
    (hn : ∀ i, Full (μ i)) (hw : ∀ i ∈ t, w i ∈ (μ i).atoms)
    (he : Close μ ν X k ε) (hj : j+t.card ≤ k) :
    Close (pin μ t w) (restricted ν μ X t w) X j (ε*C^t.card) := by
  intro u hu f hf L hl z
  have ht : LocalTo (u ∪ t) (fun v => f v*cylinder μ id t w v) := by
    intro a b hab
    dsimp only
    rw [hf a b (fun i hi => hab i (mem_union_left t hi))]
    exact congrArg (f b * ·) (prod_congr rfl fun i hi => by
      simp only [id_eq,hab i (mem_union_right u hi)])
  have hp := he _ ((card_union_le u t).trans (le_trans
    (Nat.add_le_add_right hu _) hj)) _ ht (L*C^t.card)
    (fun v => by
      rw [abs_mul]
      exact mul_le_mul (hl v) (cylinder_bound hc h _ _ _ _) (abs_nonneg _)
        ((abs_nonneg _).trans (hl z))) z
  rw [pin_total hn hw] at hp
  change |amount μ ν X (fun x => f (X x)) t w - _| ≤ _
  rw [exact_amount,mul_right_comm,mul_assoc]
  exact hp

end Peel
end DF.Tensor
end FourTerm
