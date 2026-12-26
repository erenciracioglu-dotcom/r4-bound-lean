module

public import FourTermBound.DVHeightBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace DQ

/-- The required instance of CY over one prime power, with a permutation
within each invariant component and the exceptional-set estimate of CY (2). -/
def LocalMotion : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (W : Inverse D) (p e : ℕ),
    0 < a → p.Prime → 0 < e → p^e ∣ D.M →
    Nstar a (a+(d+k)) + 2*j + 2*(a+(d+k))*(j+(n+s)) + 2 ≤ r →
    D.Good r → WithTail W p e

theorem LocalMotion.prime {C : ℕ} (h : LocalMotion) : PrimeMotion C := by
  intro j s n a d k r D W x ha hx _ hs p e hp he hd
  have hr : ((a+(d+k):ℕ):ℝ) ≤ x^3 := by
    rw [Nat.cast_add,Nat.cast_add,← add_assoc]
    exact hs.bounds.2.1
  exact (h _ _ _ _ _ _ _ D W p e ha hp he hd hs.rank hs.good).prime hx hp ha hr

end DQ

variable {C : ℕ} {c δ : ℝ}

theorem local_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (localMotion : DQ.LocalMotion) (forward : ToMod C c δ) :
    Claim :=
  motion_conditional hC hc hc' hδ hδ' localMotion.prime.motion forward

end FourTerm
