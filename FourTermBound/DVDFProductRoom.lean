module

public import FourTermBound.DVDFOrders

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

variable [Fintype β]

variable {B : ℝ}

/-- Product comparison on the unfixed labels. Positivity is needed only
on the listed atoms. Different labels may have different alphabets. -/
structure Accuracy (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (B : ℝ) : Prop where
  large : 100 ≤ B
  full : ∀ i, Full (μ i)
  label : (Fintype.card β:ℝ) ≤ exp (B^2)
  atom : ∀ i, ∀ x ∈ (μ i).atoms, exp (-(B^2)) ≤ (μ i).mass x
  close : Close μ ν X ⌊B^8⌋₊ (exp (-(B^19)))

variable (h : Accuracy μ ν X B)
include h

lemma Accuracy.kernel_bound (i : β) (x y : α) :
    |kernel (μ i) x y| ≤ exp (B^2) := by
  have hh : 1 ≤ exp (B^2) := one_le_exp (sq_nonneg _)
  have ht : spike (μ i) x y ≤ exp (B^2) := by
    unfold spike
    split
    · have he := inv_anti₀ (exp_pos _) (h.atom i _ ‹_ ∧ _›.1)
      rwa [exp_neg,inv_inv] at he
    exact (exp_pos _).le
  unfold kernel
  split
  · rw [abs_le]
    constructor <;> linarith only [ht,hh,spike_pos (μ i) x y]
  rw [abs_zero]
  exact (exp_pos _).le

lemma Accuracy.conditions (hk : (k:ℝ) ≤ B^2) :
    Conditions μ ν X (order B) k (10*B^3) (exp (B^2)) (exp (-(B^19))) := by
  have hb := h.large
  have hl : 1 ≤ B^3 := one_le_pow₀ (by linarith only [hb])
  exact ⟨h.full,one_le_exp (sq_nonneg _),h.kernel_bound,order_pos hb,order_even _,
    by linarith only [hl],order_room hb hk,fun s hs => h.close s (hs.trans (order_size hb hk)),
    fun d hd => order_error hb (Nat.cast_nonneg _) h.label ((Nat.cast_le.mpr hd).trans hk)⟩

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

theorem Accuracy.level (hk : (k:ℝ) ≤ B^2) (w : β → α)
    (hs : Small μ ν X a s k) (ha : ∀ x ∈ ν.atoms, |a x| ≤ exp (B^2))
    (he : Fintype.card κ = k) (hH : legal s H) :
    (∑ v : κ → β, if H v then total (μ ∘ v) univ
      (fun u => coeff μ ν X a v u ^ 2) (w ∘ v) else 0) ≤ ((10*B^3)^4)^k := by
  apply level_cost (h.conditions hk) w hs _ he hH
  intro x hx
  exact (mul_le_mul_of_nonneg_right (ha x hx) (by positivity)).trans (order_weight h.large hk)

end DF.Tensor
end FourTerm
