module

public import FourTermBound.DVDeckFactor

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

namespace Block
variable {γ : Type} [Fintype γ] [DecidableEq γ]

variable {M : Matrix γ γ ℝ} {v : α × γ → ℝ} {t : β × γ → ℝ}

variable {f : γ → (α → ℝ) → (β → ℝ) → ℝ}

variable {r : Finset (β × γ → ℤ)} {σ : Type} [Countable σ]

def sheets (M : Matrix γ γ ℝ) (X : σ → α × γ → ℝ) (U : σ → β × γ → ℝ)
    (f : γ → (α → ℝ) → (β → ℝ) → ℝ) (W : σ → ℝ≥0∞)
    (v : α × γ → ℝ) (t : β × γ → ℝ) :=
  ∑' s, W s * wrap (packed M (X s) (U s) f) v t

def fiber (A : Matrix α α ℤ) (B : Matrix α β ℤ) (M : Matrix γ γ ℝ)
    (X : σ → α × γ → ℝ) (U : σ → β × γ → ℝ)
    (f : γ → (α → ℝ) → (β → ℝ) → ℝ) (W : σ → ℝ≥0∞) (y : α × γ → ℝ) :=
  ((lattice A B).index:ℝ≥0∞)^Fintype.card γ *
    ∑' s, W s * ∑' z : ↥(lattice (wide γ A) (wide γ B)),
      ENNReal.ofReal (result A B M (X s) (U s) f (y+lift z.val))

theorem on_sheets (hA : A.det ≠ 0) (hr : Representatives (wide γ A) (wide γ B) r)
    (hM : M.det ≠ 0) (X : σ → α × γ → ℝ) (U : σ → β × γ → ℝ)
    (hf : ∀ i, Continuous (Function.uncurry (f i)))
    (hk : ∀ i, HasCompactSupport (Function.uncurry (f i)))
    (hn : ∀ i v t, 0 ≤ f i v t) (W : σ → ℝ≥0∞) (v : α × γ → ℝ) (t : β × γ → ℝ) :
    (∫⁻ q, sheets M X U f W (v + correction (wide γ A) (wide γ B) q) (t+q) ∂law r) =
      fiber A B M X U f W (mapOut (wide γ A) (wide γ B) v t) := by
  let h := fun s => shift (wide γ A) (wide γ B) (packed M (X s) (U s) f) v t
  have hm (s) : Measurable (h s) :=
    shift_meas _ _ (packed_meas _ _ _ hf) _ _
  have hj (s) : AEMeasurable (fun q => W s * h s q) (law r) :=
    (measurable_const.mul (hm s)).aemeasurable
  change (∫⁻ q, ∑' s, W s * h s q ∂law r) = _
  rw [lintegral_tsum hj,fiber,← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro s
  rw [lintegral_const_mul _ (hm s)]
  unfold h
  rw [factor hA hr hM _ _ hf hk hn,mul_left_comm]

end Block
end Cover
end FiberSum
end FourTerm
