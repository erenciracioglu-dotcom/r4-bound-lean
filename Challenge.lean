module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

public section

/-!
# An upper bound for sets of integers without four-term arithmetic progressions

There are `c > 0` and `N₀` such that for every `N ≥ N₀`, every `A ⊆ {1, …, N}` that
contains no four-term arithmetic progression `a, a + d, a + 2d, a + 3d` with `d > 0`
satisfies `|A| ≤ N · exp(-c (log N)^(1/10^44))`. Here `log` is the natural logarithm.
The constants `c` and `N₀` are not given explicitly.
-/

/-- **Four-term progression-free sets, exponent `1/10^44`.** -/
theorem FourTermBound.interval :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset ℕ, A ⊆ Finset.Icc 1 N →
        (∀ a d : ℕ, 0 < d → ¬ (a ∈ A ∧ a + d ∈ A ∧ a + 2 * d ∈ A ∧ a + 3 * d ∈ A)) →
          (A.card : ℝ) ≤ (N : ℝ) *
            Real.exp (-c * Real.log (N : ℝ) ^ ((1 : ℝ) / 10 ^ 44)) := by
  sorry
