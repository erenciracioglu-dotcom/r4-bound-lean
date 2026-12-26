module

public import FourTermBound.DVPeriodBox
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Matrix MeasureTheory FiberSum FiberSum.Cover
open scoped ENNReal

namespace Packing
variable {γ χ : Type} [Fintype γ] [DecidableEq γ] {M : Matrix γ γ ℝ} {R : ℝ}

variable {α : Type} {s : Finset α} {f : α → (γ → ℝ) → ℝ}
    {g : α → (γ → ℝ) → ℝ≥0∞} {C L : ℝ}

omit [DecidableEq γ] in
lemma from_integrals (hs : s.Nonempty) (hC : 0 ≤ C)
    (hf : ∀ i ∈ s, ∀ u, 0 ≤ f i u) (h : ∀ i ∈ s, ∀ u, ENNReal.ofReal (f i u) ≤ g i u)
    (hg : ∀ i ∈ s, Measurable (g i)) (hi : ∀ i ∈ s, (∫⁻ u in cube γ, g i u) ≤ ENNReal.ofReal C)
    (hu : ∀ u, L ≤ avg s (fun i => f i u)) : L ≤ C := by
  have hp : (0:ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have ht (u) : ENNReal.ofReal (L*s.card) ≤ ∑ i ∈ s, g i u := by
    have hv := (le_div_iff₀ hp).mp (hu u)
    apply (ENNReal.ofReal_le_ofReal hv).trans
    rw [ENNReal.ofReal_sum_of_nonneg (fun i hi => hf i hi u)]
    exact sum_le_sum fun i a => h i a u
  have he := lintegral_mono (μ:=volume.restrict (cube γ)) ht
  rw [setLIntegral_const,cube_volume,mul_one,lintegral_finsetSum s hg] at he
  replace he := he.trans (sum_le_sum hi)
  rw [sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    mul_comm (s.card:ℝ),ENNReal.ofReal_le_ofReal_iff (by positivity)] at he
  exact le_of_mul_le_mul_right he hp

end Packing
end DL
end FourTerm
