module

public import FourTermBound.DVXHeadRoom
public import FourTermBound.DVXSharpVertical

@[expose] public section

/-!
# The inputs of `window_contacts` that come from the chart and the window

Written by Claude (step C7 for `SampleContacts`, layer A of the final step).
Small facts about a chart `A`, a window `Z` of it and the split of its
variables into kept and frozen ones:

* `window_expansion`: the test of a window has a vertical expansion at the
  parameter `(B p)^2` (from `sharp_expansion`, with the accuracy `(B p)^8`);
* `kept_le`, `frozen_le`, `window_dim`: the numbers of kept and of frozen
  variables and the dimension of the frozen problem are bounded through `B p`;
* `frozen_prod`: the product of the lengths of a window in the frozen
  directions is at most `exp (τ * B p)`;
* `head_step`: the step of the block of the kept variables;
* `frozen_choice`: every frozen variable is one of the actual variables of the
  chart, with a choice of its label;
* `firstLong_front`: the first long variable is one of the kept variables;
* `firstLong_pos`: the window has positive length in its direction.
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

/-- The sizes of the expansion of a test at the parameter `x^2`. -/
lemma expansion_sizes {x : ℝ} (hx : 100 ≤ x) :
    x ≤ x^8 ∧ x ≤ x^2 ∧ 7*x^8 ≤ (x^2)^5 ∧ 14*x*x^8 ≤ (x^2)^6 ∧ (x^2)^4 = x^8 := by
  have h1 : (1:ℝ) ≤ x := by linarith only [hx]
  have h0 : 0 ≤ x := by linarith only [hx]
  have h8 : 0 ≤ x^8 := pow_nonneg h0 8
  have hx8 : x ≤ x^8 := by
    have h := pow_le_pow_right₀ h1 (show 1 ≤ 8 by norm_num)
    rwa [pow_one] at h
  have hx2 : x ≤ x^2 := by
    have h := pow_le_pow_right₀ h1 (show 1 ≤ 2 by norm_num)
    rwa [pow_one] at h
  have h2 : (7:ℝ) ≤ x^2 := by nlinarith only [hx]
  have h3 : (14:ℝ) ≤ x^3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) hx 3
    norm_num at h
    linarith only [h]
  refine ⟨hx8,hx2,?_,?_,by ring⟩
  · have e : (x^2)^5 = x^8 * x^2 := by ring
    rw [e,mul_comm 7]
    exact mul_le_mul_of_nonneg_left h2 h8
  · have e : (x^2)^6 = x*x^8*x^3 := by ring
    have e' : 14*x*x^8 = x*x^8*14 := by ring
    rw [e,e']
    exact mul_le_mul_of_nonneg_left h3 (mul_nonneg h0 h8)

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- The test of a window has a vertical expansion at the parameter `(B p)^2`. -/
theorem window_expansion (Z : Window A) : Nonempty (DJ.Expansion Z.item.F ((B p)^2)) := by
  obtain ⟨h8,h2,hs,hc,he⟩ := expansion_sizes (A.big : 100 ≤ B p)
  obtain ⟨rows,T₀,hm,hcount,happ⟩ := sharp_expansion (A.big : 100 ≤ B p) Z.data h8 h2 hs
  exact ⟨⟨rows,T₀,hm,hcount.trans (exp_monotone hc),
    fun x z => (happ x z).trans (exp_monotone (neg_le_neg he.le))⟩⟩

/-- The number of kept variables is at most `B p`. -/
lemma kept_le (A : Chart p w U) (call : Call p C δ w t I f U) (keep : Fin A.total → Prop) :
    (keptCount keep : ℝ) ≤ B p :=
  (Nat.cast_le.mpr (keptCount_le keep)).trans (A.parameters.dim call)

/-- The number of frozen variables is at most `B p`. -/
lemma frozen_le (A : Chart p w U) (call : Call p C δ w t I f U) (keep : Fin A.total → Prop) :
    (frozenCount keep : ℝ) ≤ B p :=
  (Nat.cast_le.mpr (frozenCount_le keep)).trans (A.parameters.dim call)

/-- The dimension of the frozen problem of a window is bounded through `B p`. -/
lemma window_dim (call : Call p C δ w t I f U) (Z : Window A) (keep : Fin A.total → Prop) :
    ((Z.item.d + Z.item.k * (frozenCount keep + 1) : ℕ) : ℝ) ≤ B p + B p*(B p + 1) := by
  have hd : (Z.item.d:ℝ) ≤ B p := Z.data.horiz
  have hk : (Z.item.k:ℝ) ≤ B p := Z.data.central
  have hf := frozen_le A call keep
  have hb : 100 ≤ B p := A.big
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  have hf0 : (0:ℝ) ≤ (frozenCount keep : ℝ) + 1 := by
    have h := Nat.cast_nonneg (α := ℝ) (frozenCount keep)
    linarith only [h]
  have hm : (Z.item.k:ℝ) * ((frozenCount keep:ℝ) + 1) ≤ B p*(B p + 1) :=
    mul_le_mul hk (by linarith only [hf]) hf0 (by linarith only [hb])
  linarith only [hd,hm]

/-- The product of the lengths of a window in the frozen directions. -/
lemma frozen_prod (call : Call p C δ w t I f U) (Z : Window A) {τ : ℝ} (hτ : 0 ≤ τ) :
    ((∏ s : Fin (frozenCount (longAxis A τ)),
      Z.V.len (frontEquiv (longAxis A τ) (Fin.natAdd (keptCount (longAxis A τ)) s)) : ℕ) : ℝ) ≤
      exp (τ * B p) := by
  have h1 : ∏ s : Fin (frozenCount (longAxis A τ)),
      Z.V.len (frontEquiv (longAxis A τ) (Fin.natAdd (keptCount (longAxis A τ)) s)) ≤
      ∏ _s : Fin (frozenCount (longAxis A τ)), ⌊exp τ⌋₊ :=
    Finset.prod_le_prod (fun s _ => Nat.le_floor
      ((Nat.cast_le.mpr (Z.fits.len _)).trans (frozen_side A s).le))
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at h1
  have h2 : ((⌊exp τ⌋₊ ^ frozenCount (longAxis A τ) : ℕ) : ℝ) ≤
      (exp τ) ^ frozenCount (longAxis A τ) := by
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.floor_le (exp_pos _).le) _
  rw [← Real.exp_nat_mul] at h2
  refine ((Nat.cast_le.mpr h1).trans h2).trans (exp_monotone ?_)
  rw [mul_comm τ]
  exact mul_le_mul_of_nonneg_right (frozen_le A call (longAxis A τ)) hτ

/-- The step of the block of the kept variables of a window. -/
lemma head_step (Z : Window A) (keep : Fin A.total → Prop) :
    ((Groups.head (restrict Z.V (frontEquiv keep))).step:ℝ) ≤ exp (B p) := Z.fits.step

/-- Every frozen variable is one of the actual variables of the chart. -/
lemma frozen_choice (A : Chart p w U) {τ : ℝ} (hτ : exp τ ≤ (T p:ℝ)) :
    ∃ ρ : Fin (frozenCount (longAxis A τ)) → Fin (A.large.n + A.small.n),
      ∀ s, frontEquiv (longAxis A τ) (Fin.natAdd (keptCount (longAxis A τ)) s) =
        Fin.natAdd (I.n + 32 + DS.rest p A.a) (ρ s) := by
  choose ρ hρ using fun s : Fin (frozenCount (longAxis A τ)) =>
    frozen_label A hτ _ (frontEquiv_back (longAxis A τ) s)
  exact ⟨ρ,hρ⟩

/-- The first long variable is one of the kept variables. -/
lemma firstLong_front (A : Chart p w U) {τ : ℝ} (hτ : exp τ ≤ (T p:ℝ)) :
    ∃ j₀ : Fin (keptCount (longAxis A τ)),
      frontEquiv (longAxis A τ) (Fin.castAdd (frozenCount (longAxis A τ)) j₀) =
        firstLong A := by
  apply front_of_kept (longAxis A τ)
  show exp τ ≤ ((A.sides (firstLong A) : ℕ) : ℝ)
  rw [firstLong_side]
  exact hτ

/-- A window has positive length in the direction of the first long variable. -/
lemma firstLong_pos (Z : Window A) : 0 < Z.V.len (firstLong A) :=
  lt_of_lt_of_le (by norm_num) (firstLong_two Z)

end DX
end FourTerm
