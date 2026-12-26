module

public import FourTermBound.DVDRDyadic

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open scoped ENNReal
variable {α : Type} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]
    {s : ℕ} {b C : ℝ} {g : α → ℝ}

theorem moment (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hb : 0 < b) (hc : 0 ≤ C)
    (ht : ∀ n : ℕ, μ.real {x | b*2^n ≤ g x} ≤ C * ((1/2)^n)^(s+1)) :
    Integrable (fun x => g x^s) μ ∧
    (∫ x, g x^s ∂μ) ≤ b^s + (b*2)^s*C*2 := by
  have hs : Summable (fun n : ℕ => (b*2)^s*C*(1/2)^n) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _
  have he : (∑' n : ℕ, (b*2)^s*C*(1/2)^n) = (b*2)^s*C*2 := by
    rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)]
    norm_num
  have hm (n : ℕ) : Measurable (charge g b s n) :=
    measurable_const.indicator (measurableSet_le measurable_const hg)
  have hi : (∫⁻ x, ENNReal.ofReal (g x^s) ∂μ) ≤ ENNReal.ofReal (b^s + (b*2)^s*C*2) := by
    apply (lintegral_mono (fun x => charge_point (s:=s) hb x (hn x))).trans
    rw [lintegral_add_left measurable_const,lintegral_const,measure_univ,mul_one,
      lintegral_tsum (fun n => (hm n).aemeasurable),ENNReal.ofReal_add (by positivity)
        (by positivity),← he,ENNReal.ofReal_tsum_of_nonneg (by intro n; positivity) hs]
    exact add_le_add le_rfl (tsum_le_tsum (fun n => charge_size hb hg n (ht n)))
  have h₀ : (0 : α → ℝ) ≤ᵐ[μ] fun x => g x^s :=
    Eventually.of_forall fun x => pow_nonneg (hn x) _
  have h₁ := (hg.pow_const s).aestronglyMeasurable (μ:=μ)
  refine ⟨⟨h₁,(hasFiniteIntegral_iff_ofReal h₀).mpr (hi.trans_lt ENNReal.ofReal_lt_top)⟩,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h₀ h₁]
  simpa only [ENNReal.toReal_ofReal (by positivity : 0 ≤ b^s+(b*2)^s*C*2)] using
    ENNReal.toReal_mono ENNReal.ofReal_ne_top hi

end DR
end FourTerm
