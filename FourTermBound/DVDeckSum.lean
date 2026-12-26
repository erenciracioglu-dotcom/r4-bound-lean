module

public import FourTermBound.DVDeckSolve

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

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

def wrap (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (v : α → ℝ) (t : β → ℝ) :=
  ∑' z : (α → ℤ) × (β → ℤ), F (v + lift z.1) (t + lift z.2)

def shift (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (v : α → ℝ) (t u : β → ℝ) :=
  wrap F (v+correction A B u) (t+u)

def sectionAt (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (y : α → ℝ) (t : β → ℝ) :=
  F (solve (real A) (real B) y t) t

theorem unfold_sum (hA : A.det ≠ 0) (hs : Representatives A B s)
    (F : (α → ℝ) → (β → ℝ) → ℝ≥0∞) (v : α → ℝ) (t u : β → ℝ) :
    ∑' r : ↥s, shift A B F v t (u+lift r.val) =
    ∑' z : ↥(lattice A B), ∑' k : β → ℤ,
      sectionAt A B F (mapOut A B v t+lift z.val) (t+u+lift k) := by
  unfold shift wrap
  rw [← tsum_prod,← tsum_prod]
  let E := Equiv.ofBijective _ (bijective hA hs)
  rw [← E.tsum_eq]
  apply tsum_congr
  rintro ⟨r,w,x⟩
  change F _ _ = sectionAt A B F (mapOut A B v t+lift (label A B w x).val)
    (t+u+lift (x+r.val))
  rw [sectionAt,deck_solve hA,lift_add x r.val]
  congr 1
  abel

end Cover
end FiberSum
end FourTerm
