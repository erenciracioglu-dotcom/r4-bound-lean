module

public import FourTermBound.DVXWindowLengths

@[expose] public section

/-!
# The first long variable of a chart, for section 2 on a window

Written by Claude (step C7 for `SampleContacts`, the facts of the chart,
third piece). Section 2 of the note needs one kept variable `j₀` and a number
`N` with several conditions (`hN`, `hn`, `hj`, `hNl`, `hNb` of
`window_contacts`). The variable is the first long variable of the chart
(`firstLong`), whose side is `T p`, and `N` is the length of the window in
that direction:

* `firstLong_len_le`, `firstLong_len_ge`: `T p * exp (-(B p)) ≤ N ≤ T p`;
* `firstLong_two`: `2 ≤ N`;
* `firstLong_edge`: `N ≤ 4 * edge` for the edge of the block of the kept
  variables in that direction;
* `firstLong_log_le`, `firstLong_log_ge`: `P p - B p ≤ log N ≤ P p`.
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

variable {p d : ℕ} {w : ℝ} {I : Box} {U : Fiber I d} {A : Chart p w U}

/-- The first long variable of a chart. -/
def firstLong (A : Chart p w U) : Fin A.total :=
  Fin.castAdd A.actual ⟨0,by unfold Chart.longs; omega⟩

lemma firstLong_side (A : Chart p w U) : A.sides (firstLong A) = T p := A.sides_long _

lemma firstLong_val (A : Chart p w U) : (firstLong A).val < I.n + 32 := by
  show (0:ℕ) < I.n + 32
  omega

lemma firstLong_len_le (Z : Window A) : Z.V.len (firstLong A) ≤ T p :=
  (Z.fits.len (firstLong A)).trans_eq (firstLong_side A)

lemma firstLong_len_ge (Z : Window A) :
    (T p:ℝ) * exp (-(B p)) ≤ Z.V.len (firstLong A) := by
  have h := Z.fits.length (firstLong A)
  have e : A.box.H (firstLong A) = T p := firstLong_side A
  rw [e] at h
  exact h

lemma firstLong_two (Z : Window A) : 2 ≤ Z.V.len (firstLong A) := by
  have h1 := firstLong_len_ge Z
  have h2 : exp (3*B p) ≤ (T p:ℝ) := Chart.long_min A.big
  have h3 : exp (3*B p) * exp (-(B p)) ≤ (T p:ℝ) * exp (-(B p)) :=
    mul_le_mul_of_nonneg_right h2 (exp_pos _).le
  rw [← exp_add] at h3
  have h4 : (2:ℝ) ≤ exp (3*B p + -(B p)) := by
    have h5 := add_one_le_exp (3*B p + -(B p))
    linarith only [h5,A.big]
  have h6 : (2:ℝ) ≤ (Z.V.len (firstLong A) : ℝ) := h4.trans (h3.trans h1)
  exact_mod_cast h6

/-- The condition `hj` of `window_contacts` for the first long variable. -/
lemma firstLong_edge (Z : Window A) (keep : Fin A.total → Prop) (j₀ : Fin (keptCount keep))
    (hj₀ : frontEquiv keep (Fin.castAdd (frozenCount keep) j₀) = firstLong A) :
    (Z.V.len (firstLong A) : ℝ) ≤
      4 * DH.edge (Groups.head (restrict Z.V (frontEquiv keep))).box j₀ := by
  have h2 : (2:ℝ) ≤ (Z.V.len (firstLong A) : ℝ) := by exact_mod_cast firstLong_two Z
  have hpos : 0 < Z.V.len (firstLong A) := Z.V.nonempty _
  show (Z.V.len (firstLong A) : ℝ) ≤
    4 * ((Z.V.len (frontEquiv keep (Fin.castAdd (frozenCount keep) j₀)) - 1 : ℕ) : ℝ)
  rw [hj₀,Nat.cast_pred hpos]
  linarith only [h2]

lemma firstLong_log_le (Z : Window A) : log (Z.V.len (firstLong A) : ℝ) ≤ P p := by
  rw [P]
  exact Real.log_le_log (Nat.cast_pos.mpr (Z.V.nonempty _))
    (Nat.cast_le.mpr (firstLong_len_le Z))

lemma firstLong_log_ge (Z : Window A) : P p - B p ≤ log (Z.V.len (firstLong A) : ℝ) := by
  have hT : 0 < (T p:ℝ) := time_pos p
  have h := Real.log_le_log (mul_pos hT (exp_pos _)) (firstLong_len_ge Z)
  rw [Real.log_mul hT.ne' (exp_pos _).ne',Real.log_exp] at h
  rw [P]
  linarith only [h]

end DX
end FourTerm
