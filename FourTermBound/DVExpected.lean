module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import FourTermBound.DVFinite

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open MeasureTheory

variable {α β : Type} [MeasurableSpace α] {ν : Measure α}

/-- Bundling integrability and the value lets us move finite signed
averages through a continuous probability law without any limit argument. -/
structure Expected (ν : Measure α) (f : α → ℝ) (x : ℝ) : Prop where
  finite : Integrable f ν
  value : ∫ z, f z ∂ν = x

namespace Expected
variable {f : α → ℝ} {x : ℝ}

lemma start (h : Integrable f ν) : Expected ν f (∫ z, f z ∂ν) := ⟨h,rfl⟩

lemma zero : Expected ν (fun _ => 0) 0 := ⟨integrable_zero _ _ _,integral_zero _ _⟩

lemma mul (c : ℝ) (h : Expected ν f x) : Expected ν (fun z => c * f z) (c*x) :=
  ⟨h.finite.const_mul c,by rw [integral_const_mul,h.value]⟩

lemma branch (P : Prop) [Decidable P] (h : Expected ν f x) :
    Expected ν (fun z => if P then f z else 0) (if P then x else 0) := by
  by_cases hp : P
  · simpa only [ite_eq_left hp] using h
  simp only [ite_eq_right hp]
  exact zero

lemma mean (s : Finset β) {g : β → α → ℝ} {w : β → ℝ}
    (h : ∀ b ∈ s, Expected ν (g b) (w b)) :
    Expected ν (fun z => avg s fun b => g b z) (avg s w) := by
  have h₀ : ∀ b ∈ s, Integrable (g b) ν := fun b hb => (h b hb).finite
  refine ⟨(integrable_finsetSum s h₀).div_const _,?_⟩
  unfold avg
  rw [integral_div,integral_finsetSum s h₀]
  exact congrArg (fun y : ℝ => y / s.card) (sum_congr rfl fun b hb => (h b hb).value)

lemma select [IsProbabilityMeasure ν] (h : Expected ν f x) {a : ℝ} (ha : a < x) :
    ∃ z, a < f z := by
  by_contra! h'
  have ht := integral_mono h.finite (integrable_const a) h'
  rw [h.value,integral_const,probReal_univ,one_smul] at ht
  exact ha.not_ge ht

end Expected
end FourTerm
