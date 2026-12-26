module

public import FourTermBound.DVCXVariation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid MeasureTheory
namespace CX
variable {f g : ℝ → ℝ} {a b C : ℝ}


lemma pieces_integral (hf : ∀ t, HasDerivAt f (g t) t) (hg : Continuous g)
    (hc : ∀ t, |f t| ≤ C) (hab : a ≤ b)
    (S : Finset ℝ) (hn : ∀ t ∈ Set.Ioo a b, g t = 0 → t ∈ S) :
    (∫ x in a..b, |g x|) ≤ 2*C*2^S.card := by
  have hC := (abs_nonneg _).trans (hc 0)
  induction S using Finset.induction_on generalizing a b with
  | empty =>
    rw [card_empty,pow_zero,mul_one]
    exact sign_integral hf hg hc hab fun t ht he => notMem_empty _ (hn t ht he)
  | @insert t S ht ih =>
    rw [card_insert_of_notMem ht,pow_succ,← mul_assoc,mul_two]
    by_cases h : t ∈ Set.Ioo a b
    · rw [← intervalIntegral.integral_add_adjacent_intervals
        (hg.abs.intervalIntegrable a t) (hg.abs.intervalIntegrable t b)]
      exact add_le_add (ih h.1.le (fun x hx he =>
        (mem_insert.mp (hn x ⟨hx.1,hx.2.trans h.2⟩ he)).resolve_left hx.2.ne))
        (ih h.2.le (fun x hx he =>
          (mem_insert.mp (hn x ⟨h.1.trans hx.1,hx.2⟩ he)).resolve_left hx.1.ne'))
    apply le_add_of_le_of_nonneg _ (by positivity)
    exact ih hab fun x hx he => (mem_insert.mp (hn x hx he)).resolve_left
      (fun hxt => h (hxt ▸ hx))

/-- Only the zeros of the derivative matter. For rational functions a
polynomial clearing denominators suffices, independently of its coefficients. -/
def RootControl (g : ℝ → ℝ) (n : ℕ) :=
  ∃ p : Polynomial ℝ, p.natDegree ≤ n ∧ ∀ t, g t = 0 ↔ p.eval t = 0

theorem RootControl.variation {n : ℕ} (hn : RootControl g n) (hf : ∀ t, HasDerivAt f (g t) t)
    (hg : Continuous g) (hc : ∀ t, |f t| ≤ C) (hab : a ≤ b) :
    (∫ x in a..b, |g x|) ≤ 2*C*2^n := by
  have hC := (abs_nonneg _).trans (hc 0)
  obtain ⟨p,hp,he⟩ := hn
  by_cases hz : p = 0
  · have ht : ∀ x, g x = 0 := fun x => (he x).mpr (by simp [hz])
    simp only [ht,abs_zero,intervalIntegral.integral_zero]
    positivity
  apply (pieces_integral hf hg hc hab p.roots.toFinset (fun t _ h =>
    Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hz).mpr ((he t).mp h)))).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num)
    (p.roots.toFinset_card_le.trans (p.card_roots'.trans hp))) (by positivity)

end CX
end FourTerm
