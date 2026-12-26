module

public import FourTermBound.DVWholeMove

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

lemma total_meas (M : Matrix γ γ ℝ) (hf : ∀ i, Continuous (f i))
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) : Measurable (total M f X W) := by
  unfold total
  apply Measurable.tsum
  intro s
  apply measurable_const.mul
  apply Measurable.tsum
  intro b
  refine (ENNReal.continuous_ofReal.comp ?_).measurable
  unfold entry
  apply continuous_const.mul
  apply continuous_finsetProd
  intro i _
  exact (hf i).comp ((continuous_take i).comp
    (continuous_const.add (continuous_id.add continuous_const)))

theorem average (h : (left e R).det ≠ 0)
    (hr : Representatives (wide γ (left e R)) (wide γ (right e R)) r)
    (hM : M.det ≠ 0)
    (hf : ∀ i, Continuous (f i)) (hk : ∀ i, HasCompactSupport (f i)) (hn : ∀ i v, 0 ≤ f i v)
    (hg : ∀ i, picked e R (f i) = g i)
    (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ) :
    (∫⁻ q, total M f X W (v + move e R M q) ∂law r) = outer R M g X W v := by
  have ha := on_sheets h hr hM (fun s => upper e (v+X s)) (fun s => lower e (v+X s))
    (f:=part e f) (fun i => divide_cont e (hf i)) (fun i => divide_compact e (hk i))
    (fun i _ _ => hn i _) W 0 0
  have hz : mapOut (wide γ (left e R)) (wide γ (right e R)) 0 0 = 0 := by simp [mapOut]
  simp only [zero_add,hz] at ha
  simp_rw [move,to_sheets]
  exact ha.trans (fiber_eq M e R hg X W v)

end Whole
end FiberSum.Split
end FourTerm
