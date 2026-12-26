module

public import FourTermBound.DVDeckHit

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
  [DecidableEq γ] [Countable σ] {e : α ↪ ι} {R : Matrix α ι ℤ}
  {M : Matrix γ γ ℝ} {f : γ → (ι → ℝ) → ℝ}

variable {X : σ → ι × γ → ℝ} {W : σ → ℝ≥0∞}

variable {r : Finset (Free e × γ → ℤ)} {g : γ → (α → ℝ) → ℝ}

variable {v : ι × γ → ℝ} {b : α × γ → ℤ} {u : α × γ → ℝ} {cut : ℝ} {ok : σ → Prop}

namespace Matches
variable (h : Matches R M g v X W ok b u cut)
include h

omit [Countable σ] [DecidableEq α] in
lemma exact_one (s : σ) (hs : W s ≠ 0) (hh : ok s) (hb : Hit R b) :
    ∑' z : Deck R γ, outputAtom R M g v X s z =
      ENNReal.ofReal cut * ENNReal.ofReal (mass M g u) := by
  let t : Deck R γ := ⟨b,hb⟩
  rw [tsum_eq_single t]
  · have he : outputAtom R M g v X s t = ENNReal.ofReal (mass M g u) := by
      unfold outputAtom
      rw [show t.val = b from rfl,h.at_target s hs hh]
    rw [← he]
    by_cases hz : outputAtom R M g v X s t = 0
    · rw [hz,mul_zero]
    rw [(h.out s hs t hz).2.2,ENNReal.ofReal_one,one_mul]
  intro z hne
  exact Classical.byContradiction fun hz => hne (Subtype.ext (h.out s hs z hz).2.1)

omit [Countable σ] [DecidableEq α] in
lemma by_sheet (s : σ) :
    W s * (∑' z : Deck R γ, outputAtom R M g v X s z) =
      (if ok s then W s else 0) *
        (if Hit R b then ENNReal.ofReal cut * ENNReal.ofReal (mass M g u) else 0) := by
  by_cases hs : W s = 0
  · simp [hs]
  by_cases ho : ok s ∧ Hit R b
  · rw [ite_eq_left ho.1,ite_eq_left ho.2,h.exact_one s hs ho.1 ho.2]
  have he (z : Deck R γ) : outputAtom R M g v X s z = 0 := by
    by_contra hz
    obtain ⟨hh,hb,_⟩ := h.out s hs z hz
    exact ho ⟨hh,hb ▸ z.property⟩
  simp only [he,tsum_zero,mul_zero]
  split_ifs <;> simp_all only [zero_mul,mul_zero,not_true_eq_false,and_self]

omit [Countable σ] [DecidableEq α] in
theorem collapse :
    outer R M g X W v = ((subgroup R).index:ℝ≥0∞)^Fintype.card γ *
      (weighted W ok * (if Hit R b then ENNReal.ofReal cut * ENNReal.ofReal (mass M g u) else 0)) := by
  rw [outer,weighted,← ENNReal.tsum_mul_right]
  exact congrArg (_ * ·) (tsum_congr h.by_sheet)

omit [Countable σ] [DecidableEq α] in
theorem collapse_real (hn : ∀ i x, 0 ≤ g i x) (hc : 0 ≤ cut) :
    (outer R M g X W v).toReal =
      ((subgroup R).index:ℝ)^Fintype.card γ *
      ((weighted W ok).toReal * (if Hit R b then cut * mass M g u else 0)) := by
  have hm : 0 ≤ mass M g u := mul_nonneg (by positivity)
    (prod_nonneg fun i _ => hn i _)
  rw [h.collapse]
  split <;> simp [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc,ENNReal.toReal_ofReal hm]

end Matches
end Whole
end FiberSum.Split
end FourTerm
