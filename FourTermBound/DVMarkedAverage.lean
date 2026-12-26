module

public import FourTermBound.DVWholeMeasure
public import FourTermBound.DVSheetOffsets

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

variable [MeasurableSpace τ] [MeasurableSingletonClass τ] [Nonempty τ]

omit [MeasurableSpace τ] [MeasurableSingletonClass τ] [Nonempty τ] in
lemma shift_measurable (hf : ∀ i, Continuous (f i)) (v : ι × γ → ℝ)
    (C : σ → (ι × γ → ℤ) → ℝ≥0∞) (X : σ → ι × γ → ℝ) :
    Measurable (fun u => marked M f X C (v+action M u)) := by
  unfold marked
  simp_rw [shift_entry]
  apply Measurable.tsum
  intro s
  apply Measurable.tsum
  intro h
  exact measurable_const.mul (ENNReal.continuous_ofReal.comp
    ((packet_cont M hf _).comp (continuous_id.add continuous_const))).measurable

theorem mean_marked (hm : M.det ≠ 0) (hf : ∀ i, Continuous (f i))
    (hn : ∀ i v, 0 ≤ f i v) (hp : ∀ i, ∫ v, f i v = 1)
    (hu : ∀ s h, ∑' i, C s (h-R i) = (Fintype.card τ:ℝ≥0∞) * wt s)
    (X : σ → ι × γ → ℝ) (v : ι × γ → ℝ) :
    (∫⁻ u, marked M f X C (v+action M u) ∂phaseLaw R) = ∑' s, wt s := by
  rw [phases_formula R (shift_measurable hf v C X)]
  simp_rw [act_add,← add_assoc,marked_sum hu]
  have hh : Measurable (fun u => total M f X wt (v+action M u)) :=
    (total_meas M hf X wt).comp (by unfold action; fun_prop)
  rw [lintegral_const_mul _ hh,mass_total hm hf hn hp,← mul_assoc,
    ENNReal.inv_mul_cancel (by positivity) (by simp),one_mul]

end Whole
end FiberSum.Split
end FourTerm
