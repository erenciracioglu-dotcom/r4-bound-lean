module

public import FourTermBound.DVXKeepSides

@[expose] public section

/-!
# The lengths of a window in the kept and in the frozen directions

Written by Claude (step C7 for `SampleContacts`, the facts of the chart,
second piece). A window of a chart is a slice of its box at the scale `B p`:
in every direction its length is at least the side times `exp (-(B p))` and
at most the side, and its step is at most `exp (B p)`. With the variables kept
by the length of the side (`longAxis A τ`):

* `kept_edge`, `kept_edge_lt`: the block of the kept variables has edges of
  at least `exp (τ - B p) - 1`, so more than `exp x` when
  `0 ≤ x` and `x + 1 ≤ τ - B p` (for the conditions `edges` and `hedge` of
  `window_contacts`);
* `frozen_side`: the side of a frozen variable is less than `exp τ` (for
  `hfro`);
* `frozen_span`: the sum over the frozen variables of step times length, plus
  one, is at most `exp Lz` when `0 ≤ τ + 2 * B p`, `τ + 2 * B p + 1 ≤ Lz` and the number of
  frozen variables is at most `exp (B p)` (for `hz`).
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

lemma frozenCount_le {N : ℕ} (keep : Fin N → Prop) : frozenCount keep ≤ N := by
  have h := Fintype.card_subtype_le (fun i : Fin N => ¬ keep i)
  rwa [Fintype.card_fin] at h

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- The length of the block of the front variables is the length of the
window in the renamed direction. -/
lemma head_len (Z : Window A) (keep : Fin A.total → Prop) (j : Fin (keptCount keep)) :
    (Groups.head (restrict Z.V (frontEquiv keep))).len j =
      Z.V.len (frontEquiv keep (Fin.castAdd (frozenCount keep) j)) := rfl

/-- The edges of the block of the kept variables. -/
lemma kept_edge (Z : Window A) {τ : ℝ} (j : Fin (keptCount (longAxis A τ))) :
    exp (τ - B p) - 1 ≤
      (DH.edge (Groups.head (restrict Z.V (frontEquiv (longAxis A τ)))).box j : ℝ) := by
  have hk : exp τ ≤ (A.sides (frontEquiv (longAxis A τ)
      (Fin.castAdd (frozenCount (longAxis A τ)) j)) : ℝ) :=
    frontEquiv_front (longAxis A τ) j
  have hl := Z.fits.length (frontEquiv (longAxis A τ)
    (Fin.castAdd (frozenCount (longAxis A τ)) j))
  have hlen : exp (τ - B p) ≤ (Z.V.len (frontEquiv (longAxis A τ)
      (Fin.castAdd (frozenCount (longAxis A τ)) j)) : ℝ) := by
    refine le_trans ?_ hl
    rw [sub_eq_add_neg,exp_add]
    exact mul_le_mul_of_nonneg_right hk (exp_pos _).le
  have hpos : 0 < Z.V.len (frontEquiv (longAxis A τ)
      (Fin.castAdd (frozenCount (longAxis A τ)) j)) := Z.V.nonempty _
  show exp (τ - B p) - 1 ≤ ((Z.V.len (frontEquiv (longAxis A τ)
      (Fin.castAdd (frozenCount (longAxis A τ)) j)) - 1 : ℕ) : ℝ)
  rw [Nat.cast_pred hpos]
  linarith only [hlen]

/-- The edges of the block of the kept variables exceed `exp x` when
`x + 1 ≤ τ - B p`. -/
lemma kept_edge_lt (Z : Window A) {τ x : ℝ} (hx : 0 ≤ x) (h : x + 1 ≤ τ - B p)
    (j : Fin (keptCount (longAxis A τ))) :
    exp x <
      (DH.edge (Groups.head (restrict Z.V (frontEquiv (longAxis A τ)))).box j : ℝ) := by
  refine lt_of_lt_of_le ?_ (kept_edge Z j)
  have h2 : (2:ℝ) < exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0)
    linarith only [this]
  have h1 : 1 ≤ exp x := one_le_exp hx
  have he : exp (x + 1) ≤ exp (τ - B p) := exp_monotone h
  rw [exp_add] at he
  have hm : 2 * exp x < exp x * exp 1 := by
    rw [mul_comm (exp x)]
    exact mul_lt_mul_of_pos_right h2 (exp_pos x)
  linarith only [he,hm,h1]

/-- The side of a frozen variable is less than `exp τ`. -/
lemma frozen_side (A : Chart p w U) {τ : ℝ} (t : Fin (frozenCount (longAxis A τ))) :
    (A.sides (frontEquiv (longAxis A τ)
      (Fin.natAdd (keptCount (longAxis A τ)) t)) : ℝ) < exp τ := by
  have h := frontEquiv_back (longAxis A τ) t
  unfold longAxis at h
  exact not_le.mp h

/-- The span of a window in the frozen directions. -/
lemma frozen_span (Z : Window A) {τ Lz : ℝ}
    (hcnt : (frozenCount (longAxis A τ) : ℝ) ≤ exp (B p)) (hτ : 0 ≤ τ + 2 * B p)
    (h : τ + 2 * B p + 1 ≤ Lz) :
    1 + ∑ t : Fin (frozenCount (longAxis A τ)),
      (Z.V.step:ℝ) * Z.V.len (frontEquiv (longAxis A τ)
        (Fin.natAdd (keptCount (longAxis A τ)) t)) ≤ exp Lz := by
  have hterm : ∀ t ∈ (univ : Finset (Fin (frozenCount (longAxis A τ)))),
      (Z.V.step:ℝ) * Z.V.len (frontEquiv (longAxis A τ)
        (Fin.natAdd (keptCount (longAxis A τ)) t)) ≤ exp (B p) * exp τ := by
    intro t _
    have hl : (Z.V.len (frontEquiv (longAxis A τ)
        (Fin.natAdd (keptCount (longAxis A τ)) t)) : ℝ) ≤ exp τ :=
      (Nat.cast_le.mpr (Z.fits.len _)).trans (frozen_side A t).le
    exact mul_le_mul Z.fits.step hl (Nat.cast_nonneg _) (exp_pos _).le
  have hsum := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hpos : 0 ≤ exp (B p) * exp τ := mul_nonneg (exp_pos _).le (exp_pos _).le
  have h3 : (frozenCount (longAxis A τ) : ℝ) * (exp (B p) * exp τ) ≤
      exp (B p) * (exp (B p) * exp τ) := mul_le_mul_of_nonneg_right hcnt hpos
  have e : exp (B p) * (exp (B p) * exp τ) = exp (τ + 2 * B p) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have h1 : (1:ℝ) ≤ exp (τ + 2 * B p) := one_le_exp hτ
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have he : exp (τ + 2 * B p) * exp 1 ≤ exp Lz := by
    rw [← exp_add]
    exact exp_monotone h
  have hp2 : 0 < exp (τ + 2 * B p) := exp_pos _
  have hm : 2 * exp (τ + 2 * B p) ≤ exp (τ + 2 * B p) * exp 1 := by
    rw [mul_comm (exp (τ + 2 * B p))]
    exact mul_le_mul_of_nonneg_right h2 hp2.le
  linarith only [hsum,h3,e,h1,he,hm]

end DX
end FourTerm
