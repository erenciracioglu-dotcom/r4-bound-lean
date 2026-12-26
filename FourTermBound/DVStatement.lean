module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/- The target of the verification. Compare Erdos142.APFree and Erdos142.r in WBase. -/
namespace FourTerm
open Finset

def APFree (k : ℕ) (S : Finset ℕ) : Prop :=
  ∀ a d : ℕ, 0 < d → ¬ ∀ i < k, a + i * d ∈ S

open Classical in
noncomputable def r (k N : ℕ) : ℕ :=
  ((Icc 1 N).powerset.filter (fun S => APFree k S)).sup (fun S => S.card)

def Claim : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    (r 4 N : ℝ) ≤ (N : ℝ) *
      Real.exp (-c * (Real.log (N : ℝ)) ^ (1 / (10 : ℝ) ^ 44 : ℝ))

end FourTerm
