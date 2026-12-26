module

public import FourTermBound.DVDFProperSlice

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

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

variable [Fintype β] {S : Finset κ} {j : κ}

def Levels (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (q k : ℕ)
    (R C : ℝ) :=
  ∀ {s : Finset β} {a : Ω → ℝ}, Small μ ν X a s k → Bounded ν a C k q →
    ∀ {κ : Type} [Fintype κ] [DecidableEq κ], Fintype.card κ = k →
      ∀ H : (κ → β) → Prop, legal s H → ∀ S z,
      sectionSum μ (array μ ν X a H) S z ≤ (R^(2*k))^2

lemma basic (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (q : ℕ) (R C : ℝ) (w : β → α) : Levels μ ν X q 0 R C := by
  intro s a hs _ κ inst inst' he H _ S z
  have : IsEmpty κ := Fintype.card_eq_zero_iff.mp he
  have ht : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i => isEmptyElim i
  rw [sectionSum,ht,empty,mul_zero,pow_zero,one_pow,array]
  split
  · have hh := (abs_mass _ _).trans (hs.abs_bound w)
    have he' : coeff μ ν X a (Prod.fst ∘ z) (Prod.snd ∘ z) = mass ν a := by
      simp [coeff,feature]
    rw [he',← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) hh 2).trans_eq (one_pow _)
  norm_num

lemma proper_step (h : Conditions μ ν X q (k+1) R C ε)
    (prev : Levels μ ν X q k R C) (hs : Small μ ν X a s (k+1))
    (ha : Bounded ν a C (k+1) q) (he : Fintype.card κ = k+1)
    (hH : legal s H) : Proper μ (array μ ν X a H) R := by
  intro S hS z
  rw [he]
  have hn : ∃ j, j ∉ S := by
    by_contra! ht
    exact hS (eq_univ_of_forall ht)
  obtain ⟨j,hj⟩ := hn
  by_cases hi : (z j).1 ∈ s
  · have hh : Fintype.card (Rest j) = k := Nat.succ.inj ((without j).trans he)
    obtain ⟨T,ht⟩ := split_slot hj μ ν X a H z
    rw [ht]
    apply le_trans _ (three_cost h.scale k)
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact prev (hs.restrict hi (Nat.succ_pos _) (z j).2)
      (h.frozen ha (Nat.succ_pos _) _ _) hh _ (hH.rest j (z j).1) T _
  rw [absent hH hj z hi]
  exact sq_nonneg _

lemma next_level (h : Conditions μ ν X q (k+1) R C ε)
    (prev : Levels μ ν X q k R C) (w : β → α) : Levels μ ν X q (k+1) R C := by
  intro s a hs ha κ inst inst' he H hH S z
  have hp := proper_step h prev hs ha he hH
  rw [← he]
  by_cases ht : S = univ
  · subst S
    have hh : Conditions μ ν X q (Fintype.card κ) R C ε := he.symm ▸ h
    have hb : Bounded ν a C (Fintype.card κ) q := he.symm ▸ ha
    have hm := hs.abs_bound w
    exact signed_level hh.normal (centered hh.full (fun v hv => (hH v hv).1) ν X a) hp
      (by omega) hh.count hh.even (by linarith only [hh.scale]) hh.room hh.close
      (hh.slots rfl hm H) (hh.error _ le_rfl) (hh.bound hb) hm z
      (duality hh.full ν X a H z).le w
  exact hp S ht z

theorem Conditions.levels (h : Conditions μ ν X q k R C ε) (w : β → α) :
    Levels μ ν X q k R C := by
  induction k with
  | zero => exact basic μ ν X _ _ _ w
  | succ k ih => exact next_level h (ih (h.weaken (Nat.le_succ k))) w

end DF.Tensor
end FourTerm
