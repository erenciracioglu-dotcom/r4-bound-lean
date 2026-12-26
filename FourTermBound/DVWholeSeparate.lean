module

public import FourTermBound.DVWholeExist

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

def Averaged (σ : Type) (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ)
    (f : γ → (ι → ℝ) → ℝ) (g : γ → (α → ℝ) → ℝ) : Prop :=
  ∃ ν : Measure (ι × γ → ℝ), IsProbabilityMeasure ν ∧
    (∀ᵐ q ∂ν, ∀ i, (real R).mulVec (take q i) = 0) ∧
    ∀ (X : σ → ι × γ → ℝ) (W : σ → ℝ≥0∞) (v : ι × γ → ℝ),
      (∫⁻ q, total M f X W (v + q) ∂ν) = outer R M g X W v

theorem separated (σ : Type) [Countable σ] (hM : M.det ≠ 0)
    (hf : ∀ i, Continuous (f i)) (hk : ∀ i, HasCompactSupport (f i))
    (hn : ∀ i v, 0 ≤ f i v)
    (hg : ∀ i, ∃ e : α ↪ ι, (left e R).det ≠ 0 ∧ picked e R (f i) = g i) :
    Averaged σ R M f g := by
  cases isEmpty_or_nonempty γ with
  | inl hγ =>
    let _ : Unique (Deck R γ) := {
      default := ⟨0,fun i => isEmptyElim i⟩
      uniq := fun _ => Subtype.ext (Subsingleton.elim _ _) }
    refine ⟨Measure.dirac 0,inferInstance,Filter.Eventually.of_forall (fun _ i => isEmptyElim i),?_⟩
    intro X W v
    rw [lintegral_dirac]
    simp only [total,outer,Fintype.card_eq_zero,pow_zero,one_mul]
    apply tsum_congr
    intro s
    simp [entry]
  | inr hγ =>
    obtain ⟨e,h,_⟩ := hg (Classical.choice hγ)
    obtain ⟨ν,hν,hk',he⟩ := exists_average (σ:=σ) h hM
    refine ⟨ν,hν,hk',he f g hf hk hn ?_⟩
    intro i
    obtain ⟨e',h',hi⟩ := hg i
    exact (switch_pivot h h' (hf i) (hk i) (hn i)).trans hi

end Whole
end FiberSum.Split
end FourTerm
