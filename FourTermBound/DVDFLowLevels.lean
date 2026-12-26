module

public import FourTermBound.DVDFLevelArrays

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

/-- DF (5) for an arbitrary selected collection of ordered injective tuples,
including a single ordering per support. The weighted density may be signed. -/
theorem low_levels (h : Conditions μ ν X q k R C ε) (w : β → α)
    (hs : Small μ ν X a s k) (ha : Bounded ν a C k q)
    (he : Fintype.card κ = k) (hH : legal s H) :
    (∑ v : κ → β, if H v then total (μ ∘ v) univ
      (fun u => coeff μ ν X a v u ^ 2) (w ∘ v) else 0) ≤ (R^(2*k))^2 := by
  by_cases hex : ∃ v, H v
  · obtain ⟨v,_⟩ := hex
    have hh := h.levels w hs ha he H hH univ (join v (w ∘ v))
    rw [sectionSum,unbundle μ _ _ (fun v => w ∘ v)] at hh
    apply le_trans _ hh
    apply sum_le_sum
    intro y _
    by_cases hy : H y
    · simp only [array_read,ite_eq_left hy,le_refl]
    simp only [array_read,ite_eq_right hy,zero_pow (by decide : (2:ℕ) ≠ 0),zero_total,le_refl]
  push Not at hex
  rw [sum_eq_zero (fun v _ => ite_eq_right (hex v))]
  exact sq_nonneg _

/-- Same statement at the convenient normalization R² per order in the
norm. Squaring gives R⁴ per order in the sum of squares. -/
theorem level_cost (h : Conditions μ ν X q k R C ε) (w : β → α)
    (hs : Small μ ν X a s k) (ha : Bounded ν a C k q)
    (he : Fintype.card κ = k) (hH : legal s H) :
    (∑ v : κ → β, if H v then total (μ ∘ v) univ
      (fun u => coeff μ ν X a v u ^ 2) (w ∘ v) else 0) ≤ (R^4)^k := by
  apply (low_levels h w hs ha he hH).trans
  rw [← pow_mul,← pow_mul,show 2*k*2 = 4*k by omega]

end DF.Tensor
end FourTerm
