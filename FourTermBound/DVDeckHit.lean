module

public import FourTermBound.DVOutputSupport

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

def Hit (R : Matrix α ι ℤ) (b : α × γ → ℤ) := ∀ i, take b i ∈ subgroup R

def weighted (W : σ → ℝ≥0∞) (ok : σ → Prop) := ∑' s, if ok s then W s else 0

def imagePoint (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ)
    (v : ι × γ → ℝ) (X : σ → ι × γ → ℝ) (s : σ) (b : α × γ → ℤ) :=
  action M (lift b)+transform R (v+X s)

def mass (M : Matrix γ γ ℝ) (g : γ → (α → ℝ) → ℝ) (u : α × γ → ℝ) :=
  |M.det|^Fintype.card α * ∏ i, g i (take u i)

def outputAtom (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ) (g : γ → (α → ℝ) → ℝ)
    (v : ι × γ → ℝ) (X : σ → ι × γ → ℝ) (s : σ) (z : Deck R γ) :=
  ENNReal.ofReal (mass M g (imagePoint R M v X s z.val))

/-- Every contributing term has a preimage in the support with
these images. The converse concerns only the value at the proposed label. -/
structure Matches (R : Matrix α ι ℤ) (M : Matrix γ γ ℝ)
    (g : γ → (α → ℝ) → ℝ) (v : ι × γ → ℝ) (X : σ → ι × γ → ℝ)
    (W : σ → ℝ≥0∞) (ok : σ → Prop) (b : α × γ → ℤ) (u : α × γ → ℝ) (cut : ℝ) : Prop where
  out : ∀ s, W s ≠ 0 → ∀ z : Deck R γ, outputAtom R M g v X s z ≠ 0 →
    ok s ∧ z.val = b ∧ cut = 1
  at_target : ∀ s, W s ≠ 0 → ok s → imagePoint R M v X s b = u

omit [Countable σ] in
lemma atom_preimage
    (h : ∀ i, ∃ e : α ↪ ι, (left e R).det ≠ 0 ∧ picked e R (f i) = g i)
    {s : σ} {z : Deck R γ} (hz : outputAtom R M g v X s z ≠ 0) :
    ∃ x : ι × γ → ℝ, (∀ i, (real R).mulVec (take x i) =
        take (imagePoint R M v X s z.val) i) ∧
      ∀ i, f i (take x i) ≠ 0 := by
  apply realize_rows h
  intro i he
  apply hz
  rw [outputAtom,mass,prod_eq_zero (mem_univ i) he,mul_zero,ENNReal.ofReal_zero]

end Whole
end FiberSum.Split
end FourTerm
