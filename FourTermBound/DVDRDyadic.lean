module

public import FourTermBound.DVDRWindow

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

def charge (g : α → ℝ) (b : ℝ) (s n : ℕ) : α → ℝ≥0∞ :=
  {x | b*2^n ≤ g x}.indicator (fun _ => ENNReal.ofReal ((b*2^(n+1))^s))

omit [MeasurableSpace α] in
lemma charge_point (hb : 0 < b) (x : α) (hx : 0 ≤ g x) :
    ENNReal.ofReal (g x^s) ≤ ENNReal.ofReal (b^s) + ∑' n, charge g b s n x := by
  by_cases h : g x ≤ b
  · exact le_add_right (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx h _))
  obtain ⟨n,h₁,h₂⟩ := exists_nat_pow_near ((one_le_div hb).mpr (le_of_not_ge h))
    (by norm_num : (1:ℝ) < 2)
  apply le_add_left
  apply le_trans _ (le_tsum _ n)
  rw [charge,Set.indicator_of_mem (show x ∈ {x | b*2^n ≤ g x} from (le_div_iff₀' hb).mp h₁)]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hx ((div_lt_iff₀' hb).mp h₂).le _)

lemma charge_size (hb : 0 < b) (hg : Measurable g) (n : ℕ)
    (h : μ.real {x | b*2^n ≤ g x} ≤ C * ((1/2)^n)^(s+1)) :
    (∫⁻ x, charge g b s n x ∂μ) ≤ ENNReal.ofReal ((b*2)^s*C*(1/2)^n) := by
  rw [charge,lintegral_indicator_const (measurableSet_le measurable_const hg),
    ← ENNReal.ofReal_toReal (measure_ne_top μ _),← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (b*2^(n+1))^s)).trans
  rw [pow_succ (2:ℝ),pow_succ ((1/2:ℝ)^n),div_pow,one_pow]
  exact le_of_eq (by rw [show b*(2^n*2) = (b*2)*2^n by ring,mul_pow (b*2),div_pow,one_pow]; field_simp)

end DR
end FourTerm
