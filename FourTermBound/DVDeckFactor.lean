module

public import FourTermBound.DVDeckPacked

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

variable {r : Finset (β × γ → ℤ)}

/-- The covering index occurs once for each lattice direction. The
determinant of the real basis occurs once for each output position. -/
theorem factor (hA : A.det ≠ 0) (hr : Representatives (wide γ A) (wide γ B) r)
    (hM : M.det ≠ 0) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (hf : ∀ i, Continuous (Function.uncurry (f i)))
    (hk : ∀ i, HasCompactSupport (Function.uncurry (f i)))
    (hn : ∀ i v t, 0 ≤ f i v t) (v : α × γ → ℝ) (t : β × γ → ℝ) :
    (∫⁻ q, shift (wide γ A) (wide γ B) (packed M x u f) v t q ∂law r) =
      ((lattice A B).index:ℝ≥0∞) ^ Fintype.card γ *
        ∑' z : ↥(lattice (wide γ A) (wide γ B)),
          ENNReal.ofReal (result A B M x u f (mapOut (wide γ A) (wide γ B) v t + lift z.val)) := by
  rw [project (invert γ hA) hr (packed_meas M x u hf),index,Nat.cast_pow,onLattice]
  simp_rw [pushed_packed hA B hM x u hf hk hn]

end Block
end Cover
end FiberSum
end FourTerm
