module

public import FourTermBound.DVXSizesChain

@[expose] public section

/-!
# Keeping the variables with a long side

Written by Claude (step C7 for `SampleContacts`, the facts of the chart, first
piece). The kept variables of a chart are chosen by the length of the side:
`longAxis A τ` keeps a variable when its side is at least `exp τ`.

* `front_of_kept`: a variable with the property is one of the front
  variables of the renaming `frontEquiv`.
* `long_kept`: when `exp τ` is at most `T p`, the long variables of the chart
  (the first `I.n + 32 + DS.rest p A.a` ones) are kept.
* `frozen_label`: under the same condition, a variable that is not kept is a
  label, in the form that `window_contacts` asks for (`hσ`).
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

section fronts
variable {N : ℕ} (keep : Fin N → Prop)

/-- A variable with the property is one of the front variables. -/
lemma front_of_kept {c : Fin N} (hc : keep c) :
    ∃ j : Fin (keptCount keep), frontEquiv keep (Fin.castAdd (frozenCount keep) j) = c := by
  obtain ⟨i,hi⟩ := (frontEquiv keep).surjective c
  induction i using Fin.addCases with
  | left j => exact ⟨j,hi⟩
  | right j =>
    have hb := frontEquiv_back keep j
    rw [hi] at hb
    exact absurd hc hb

end fronts

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d}

/-- The long variables of a chart are kept when `exp τ ≤ T p`. -/
lemma long_kept (A : Chart p w U) {τ : ℝ} (hτ : exp τ ≤ (T p : ℝ)) (i : Fin A.longs) :
    longAxis A τ (Fin.castAdd A.actual i) := by
  unfold longAxis
  rw [A.sides_long i]
  exact hτ

/-- A variable that is not kept is a label, when `exp τ ≤ T p`. -/
lemma frozen_label (A : Chart p w U) {τ : ℝ} (hτ : exp τ ≤ (T p : ℝ)) (c : Fin A.total)
    (hc : ¬ longAxis A τ c) :
    ∃ r : Fin (A.large.n + A.small.n), c = Fin.natAdd (I.n + 32 + DS.rest p A.a) r := by
  revert hc
  refine Fin.addCases (m := A.longs) (n := A.actual)
    (motive := fun c => ¬ longAxis A τ c →
      ∃ r : Fin (A.large.n + A.small.n), c = Fin.natAdd (I.n + 32 + DS.rest p A.a) r)
    ?_ ?_ c
  · intro i hc
    exact absurd (long_kept A hτ i) hc
  · intro r _
    exact ⟨r,rfl⟩

end DX
end FourTerm
