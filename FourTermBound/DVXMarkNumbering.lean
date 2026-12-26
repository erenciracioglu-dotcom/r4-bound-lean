module

public import FourTermBound.DVGroup

@[expose] public section

/-!
# The numbering of the variables of the left factor

Written by Claude (step C7 for `SampleContacts`, for the chart instance of
`window_product`). The coordinates of a sample come in the order of the
chart: two blocks of long variables (`a₁ + a₂` of them, then `a₃`), then
`a₄` labels. Astra's left factor takes its real variables in another order:
the `a₃` block first, then the `a₁ + a₂` block, then the labels; and the
long variables enter divided by a fixed scale. `markEquiv` is the numbering
between the two orders, `markScale` the scales, and `mark_point` says that a
sample is recovered from the variables of the left factor by
`y j = markScale j * X (markEquiv j)`, as `actual_factor` asks.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

/-- From the order of the chart to the order of the left factor. -/
def markEquiv (a₁ a₂ a₃ a₄ : ℕ) :
    Fin ((a₁ + a₂ + a₃) + a₄) ≃ Fin (a₃ + (a₁ + a₂ + a₄)) :=
  (finSumFinEquiv.symm.trans
    (Equiv.sumCongr (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) (Equiv.refl _))).trans
    ((Equiv.sumAssoc _ _ _).trans
      ((Equiv.sumCongr (Equiv.refl _) finSumFinEquiv).trans finSumFinEquiv))

lemma markEquiv_first (a₁ a₂ a₃ a₄ : ℕ) (i : Fin (a₁ + a₂)) :
    markEquiv a₁ a₂ a₃ a₄ (Fin.castAdd a₄ (Fin.castAdd a₃ i)) =
      Fin.natAdd a₃ (Fin.castAdd a₄ i) := by
  simp [markEquiv]

lemma markEquiv_paired (a₁ a₂ a₃ a₄ : ℕ) (i : Fin a₃) :
    markEquiv a₁ a₂ a₃ a₄ (Fin.castAdd a₄ (Fin.natAdd (a₁ + a₂) i)) =
      Fin.castAdd (a₁ + a₂ + a₄) i := by
  simp [markEquiv]

lemma markEquiv_label (a₁ a₂ a₃ a₄ : ℕ) (i : Fin a₄) :
    markEquiv a₁ a₂ a₃ a₄ (Fin.natAdd (a₁ + a₂ + a₃) i) =
      Fin.natAdd a₃ (Fin.natAdd (a₁ + a₂) i) := by
  simp [markEquiv]

/-- The scale of each coordinate: `s` on the long variables, one on the
labels. -/
def markScale (a₁ a₂ a₃ a₄ : ℕ) (s : ℝ) : Vec ((a₁ + a₂ + a₃) + a₄) :=
  Fin.append (fun _ => s) (fun _ => 1)

/-- A sample from the variables of the left factor. -/
theorem mark_point {a₁ a₂ a₃ a₄ : ℕ} {s : ℝ} (y : Pt ((a₁ + a₂ + a₃) + a₄))
    (xp : Vec (a₁ + a₂)) (xt : Vec a₃) (lab : Vec a₄)
    (h1 : ∀ i, (y (Fin.castAdd a₄ (Fin.castAdd a₃ i)) : ℝ) = s * xp i)
    (h2 : ∀ i, (y (Fin.castAdd a₄ (Fin.natAdd (a₁ + a₂) i)) : ℝ) = s * xt i)
    (h3 : ∀ i, (y (Fin.natAdd (a₁ + a₂ + a₃) i) : ℝ) = lab i) (j : Fin ((a₁ + a₂ + a₃) + a₄)) :
    (y j : ℝ) = markScale a₁ a₂ a₃ a₄ s j *
      Fin.append xt (Fin.append xp lab) (markEquiv a₁ a₂ a₃ a₄ j) := by
  cases j using Fin.addCases with
  | left jl =>
    cases jl using Fin.addCases with
    | left i =>
      rw [markEquiv_first,h1 i]
      simp only [markScale,Fin.append_left,Fin.append_right]
    | right i =>
      rw [markEquiv_paired,h2 i]
      simp only [markScale,Fin.append_left]
  | right i =>
    rw [markEquiv_label,h3 i]
    simp only [markScale,Fin.append_right,one_mul]

end DX
end FourTerm
