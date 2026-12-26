module

public import FourTermBound.DVDeckTest
public import FourTermBound.DVDeckContinuous
public import FourTermBound.DVSplitVolume
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover
open scoped ENNReal
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {e e' : α ↪ ι} {R : Matrix α ι ℤ}
  {g g' : (α → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}

omit [DecidableEq α] in
theorem eq_density (hc : Continuous g) (hc' : Continuous g')
    (hn : ∀ x, 0 ≤ g x) (hn' : ∀ x, 0 ≤ g' x)
    (he : ∀ H : (α → ℝ) → ℝ≥0∞, Measurable H →
      (∫⁻ x, ENNReal.ofReal (g x) * H x) = ∫⁻ x, ENNReal.ofReal (g' x) * H x) :
    g = g' := by
  apply Measure.eq_of_ae_eq (μ:=volume) _ hc hc'
  have ha : (fun x => ENNReal.ofReal (g x)) =ᵐ[volume] (fun x => ENNReal.ofReal (g' x)) := by
    apply ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
      (ENNReal.continuous_ofReal.comp hc).measurable (ENNReal.continuous_ofReal.comp hc').measurable
    intro s hs _
    have h := he (s.indicator fun _ => 1) (measurable_const.indicator hs)
    have hi (k : (α → ℝ) → ℝ) (x) : ENNReal.ofReal (k x) * s.indicator (fun _ => 1) x =
        s.indicator (fun y => ENNReal.ofReal (k y)) x := by
      by_cases hh : x ∈ s <;> simp [hh]
    simp only [hi,lintegral_indicator hs] at h
    exact h
  filter_upwards [ha] with x hx
  exact (ENNReal.ofReal_eq_ofReal_iff (hn _) (hn' _)).mp hx

omit [DecidableEq α] [Fintype ι] in
lemma unsplit_cont (e : α ↪ ι) : Continuous (unsplit e) := by
  apply continuous_pi
  intro i
  obtain ⟨a,rfl⟩ := (order e).surjective i
  cases a with
  | inl a =>
    change Continuous (fun x : (α → ℝ) × (Free e → ℝ) => unsplit e (x.1,x.2) (e a))
    simp_rw [unsplit_left]
    exact (continuous_apply _).comp continuous_fst
  | inr i =>
    change Continuous (fun x : (α → ℝ) × (Free e → ℝ) => unsplit e (x.1,x.2) (incl e i))
    simp_rw [unsplit_right]
    exact (continuous_apply _).comp continuous_snd

omit [DecidableEq α] [Fintype ι] in
lemma unsplit_back (e : α ↪ ι) (x : ι → ℝ) : unsplit e (x ∘ e,x ∘ incl e) = x := by
  funext i
  obtain ⟨a,rfl⟩ := (order e).surjective i
  cases a with
  | inl a => exact unsplit_left e (x ∘ e) (x ∘ incl e) a
  | inr i => exact unsplit_right e (x ∘ e) (x ∘ incl e) i

end FiberSum.Split
end FourTerm
