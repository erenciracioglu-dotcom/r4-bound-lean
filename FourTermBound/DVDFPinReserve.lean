module

public import FourTermBound.DVDFPinAccuracy
public import FourTermBound.DVDFDiffuse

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

/-- Reserve one block of coordinates and one factor in the error for
each further conditioning. -/
structure Precision (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (B : ℝ) (j : ℕ) : Prop where
  large : 100 ≤ B
  full : ∀ i, Full (μ i)
  label : (Fintype.card β:ℝ) ≤ exp (B^2)
  atom : ∀ i, ∀ x ∈ (μ i).atoms, exp (-(B^2)) ≤ (μ i).mass x
  close : Close μ ν X ((j+1)*⌊B^17⌋₊) (exp (-((j+1:ℝ)*B^19)))

omit [DecidableEq α] in
lemma weaken (h : Close μ ν X k ε) (hk : j ≤ k) (he : ε ≤ L) : Close μ ν X j L := by
  intro u hu g hg M hm z
  exact (h _ (hu.trans hk) _ hg _ hm z).trans (mul_le_mul_of_nonneg_right he
    ((abs_nonneg _).trans (hm z)))

omit [DecidableEq α] in
lemma Precision.inverses (h : Precision μ ν X B j) :
    ∀ i, ∀ b ∈ (μ i).atoms, ((μ i).mass b)⁻¹ ≤ exp (B^2) := by
  intro i b hb
  have he := inv_anti₀ (exp_pos _) (h.atom i b hb)
  rwa [exp_neg,inv_inv] at he

omit [DecidableEq α] in
lemma Precision.more (h : Precision μ ν X B j) :
    Close μ ν X ⌊B^17⌋₊ (exp (-(B^19))) := by
  have hb := h.large
  apply weaken h.close (by rw [Nat.add_mul,one_mul]; omega)
  rw [exp_le_exp]
  linarith only [show 0 ≤ (j:ℝ)*B^19 by positivity]

omit [DecidableEq α] in
lemma Precision.accuracy (h : Precision μ ν X B j) : Accuracy μ ν X B := by
  refine ⟨h.large,h.full,h.label,h.atom,weaken h.more (Nat.floor_mono ?_) le_rfl⟩
  exact pow_le_pow_right₀ (by linarith only [h.large]) (by decide : (8:ℕ) ≤ 17)

lemma Precision.fix (h : Precision μ ν X B (j+1)) (ht : (t.card:ℝ) ≤ B^15)
    (hw : ∀ i ∈ t, w i ∈ (μ i).atoms) :
    Precision (pin μ t w) (restricted ν μ X t w) X B j := by
  have hb := h.large
  refine ⟨hb,pin_full h.full _ _,h.label,?_,?_⟩
  · intro i b hi
    by_cases ho : i ∈ t
    · simp only [pin,ho,ite_true]
      exact exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
    simp only [pin,ho,ite_false] at hi ⊢
    exact h.atom _ _ hi
  have hp : B^15 ≤ B^17 := pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  have hk : (j+1)*⌊B^17⌋₊+t.card ≤ (j+1+1)*⌊B^17⌋₊ := by
    rw [Nat.add_mul (j+1) 1,one_mul]
    exact Nat.add_le_add_left (Nat.le_floor (ht.trans hp)) _
  apply weaken (conditioned (exp_pos _).le h.inverses h.full hw h.close hk) le_rfl
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  push_cast
  have he : B^17 ≤ B^19 := pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  linarith only [he,mul_le_mul_of_nonneg_right ht (sq_nonneg B)]


end Peel
end DF.Tensor
end FourTerm
