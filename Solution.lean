module

public import FourTermBound.DVXClaim

public section

/-!
# Proof of the advertised statement

The development is in the directory `FourTermBound`; its final theorem is
`FourTerm.DX.four_term_bound` in `FourTermBound/DVXClaim.lean`.
-/

theorem FourTermBound.interval :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
        (∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)) →
          (A.card : ℝ) ≤ (N : ℝ) *
            Real.exp (-c * Real.log (N : ℝ) ^ ((1 : ℝ) / 10 ^ 44)) := by
  classical
  obtain ⟨c, hc, N₀, h⟩ := FourTerm.DX.four_term_bound
  refine ⟨c, hc, N₀, fun N hN A hA hfree => ?_⟩
  have hf : FourTerm.APFree 4 A := by
    intro a d hd hall
    refine hfree a d hd ⟨?_, ?_, hall 2 (by norm_num), hall 3 (by norm_num)⟩
    · simpa using hall 0 (by norm_num)
    · simpa using hall 1 (by norm_num)
  have hle : A.card ≤ FourTerm.r 4 N := by
    unfold FourTerm.r
    exact Finset.le_sup (f := fun S : Finset ℕ => S.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hf⟩)
  exact (Nat.cast_le.mpr hle).trans (h N hN)
