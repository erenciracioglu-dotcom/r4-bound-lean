module

public import FourTermBound.DVFundamentalCell

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover Cover.Block
open scoped ENNReal

namespace Whole
variable {α ι γ σ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype γ]
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R₀ : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {wt : σ → ℝ≥0∞} {X : σ → ι × γ → ℝ}

variable {τ : Type} [Fintype τ] {R : τ → ι × γ → ℤ}
  {C : σ → (ι × γ → ℤ) → ℝ≥0∞}

def marked (M : Matrix γ γ ℝ) (f : γ → (ι → ℝ) → ℝ)
    (X : σ → ι × γ → ℝ) (C : σ → (ι × γ → ℤ) → ℝ≥0∞) (v : ι × γ → ℝ) :=
  ∑' s, ∑' h, C s h * ENNReal.ofReal (entry M f (v+X s) h)

lemma entry_shift (z : ι × γ → ℤ) (v x : ι × γ → ℝ) (h : ι × γ → ℤ) :
    entry M f (v+action M (lift z)+x) (h-z) = entry M f (v+x) h := by
  have he : lift (h-z) = lift h - lift z := by
    funext i
    simp [lift]
  have hu : action M (lift h - lift z) + action M (lift z) = action M (lift h) := by
    rw [← act_add,sub_add_cancel]
  rw [entry,entry,he,show action M (lift h - lift z) + (v+action M (lift z)+x) =
    action M (lift h) + (v+x) by rw [← hu]; abel]

omit [Countable σ] in
lemma marked_shift (v : ι × γ → ℝ) (z : ι × γ → ℤ) :
    marked M f X C (v+action M (lift z)) =
      ∑' s, ∑' h, C s (h-z) * ENNReal.ofReal (entry M f (v+X s) h) := by
  apply tsum_congr
  intro s
  rw [← (Equiv.subRight z).tsum_eq (fun h => C s h *
    ENNReal.ofReal (entry M f (v+action M (lift z)+X s) h))]
  simp only [Equiv.subRight_apply,entry_shift]

omit [Countable σ] in
theorem marked_sum (hu : ∀ s h, ∑' i, C s (h-R i) = (Fintype.card τ:ℝ≥0∞) * wt s)
    (v : ι × γ → ℝ) :
    (∑' i, marked M f X C (v+action M (lift (R i)))) =
      (Fintype.card τ:ℝ≥0∞) * total M f X wt v := by
  simp_rw [marked_shift]
  rw [tsum_comm,total,← ENNReal.tsum_mul_left]
  refine tsum_congr fun s => ?_
  rw [tsum_comm,← mul_assoc,← ENNReal.tsum_mul_left]
  refine tsum_congr fun h => ?_
  rw [ENNReal.tsum_mul_right,hu]

end Whole
end FiberSum.Split
end FourTerm
