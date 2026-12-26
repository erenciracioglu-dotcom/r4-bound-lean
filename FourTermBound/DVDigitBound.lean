module

public import FourTermBound.DVDetector

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

variable {r : ℕ}

lemma digit_power (hp : p.Prime) (hr : n ≤ r) :
    (Dprime r * (p-1)+1)^n ≤ p^(2*quarter r) := by
  by_cases h₀ : r = 0
  · have hn : n = 0 := by omega
    rw [hn,pow_zero]
    exact Nat.one_le_pow _ _ hp.pos
  have h₁ : 1 ≤ Dprime r := by unfold Dprime; exact Nat.succ_le_of_lt (by positivity)
  have h₂ : Dprime r * (p-1) + 1 ≤ Dprime r * p := by
    calc
      _ ≤ Dprime r * (p-1) + Dprime r := Nat.add_le_add_left h₁ _
      _ = _ := by rw [← Nat.mul_succ,show (p-1).succ = p by have := hp.pos; omega]
  have h₃ : 256 ≤ p^8 := by
    exact (show 256 = 2^8 by decide).le.trans (Nat.pow_le_pow_left hp.two_le 8)
  have h₄ : r ≤ p^r := (Nat.lt_two_pow_self (n:=r)).le.trans (Nat.pow_le_pow_left hp.two_le r)
  have h₅ : Dprime r * p ≤ p^(8+r*2+1) := by
    rw [pow_succ,pow_add,pow_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left h₄ _))
  apply (Nat.pow_le_pow_left (h₂.trans h₅) n).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right hp.pos
  apply (Nat.mul_le_mul_left _ hr).trans
  unfold quarter
  nlinarith only [show 1 ≤ r by omega,Nat.mul_le_mul_right r (show 1 ≤ r by omega)]

theorem first_digit (hp : p.Prime) (hr : n ≤ r) (e : ℕ) (A B : Fin (Dprime r) → Pt n) :
    (values p e 0 A B).card ≤ p^(2*quarter r) :=
  (digit_rank hp e A B).trans (digit_power hp hr)

end CY
end FourTerm
