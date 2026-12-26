module

public import FourTermBound.DVScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {p : ℕ}

lemma npow (hp : 100 ≤ p) {a b : ℕ} (h : a ≤ b) : p^a ≤ p^b :=
  pow_le_pow_right₀ (by omega) h

lemma npow_gain (hp : 100 ≤ p) {a b : ℕ} (h : a < b) : 100 * p^a ≤ p^b := by
  calc
    100 * p^a ≤ p * p^a := Nat.mul_le_mul_right _ hp
    _ = p^(a+1) := by rw [pow_succ, mul_comm]
    _ ≤ p^b := npow hp h

lemma npow_mul {x y a b c : ℕ} (h : x ≤ p^a) (k : y ≤ p^b) (e : a+b = c) :
    x*y ≤ p^c := by
  rw [← e, pow_add]
  exact Nat.mul_le_mul h k

lemma npow_one (hp : 100 ≤ p) (a : ℕ) : 1 ≤ p^a := by
  simpa using npow hp (Nat.zero_le a)

lemma constraints {d i : ℕ} (h : d ≤ i * p^10) (hi : i ≤ p^2) : d ≤ p^12 :=
  h.trans (npow_mul hi le_rfl rfl)

lemma spatial {n i : ℕ} (hp : 100 ≤ p) (h : n ≤ 1 + i * p^184) (hi : i ≤ p^2) :
    n ≤ p^187 := by
  have a := npow_mul hi (le_rfl : p^184 ≤ p^184) (show 2+184=186 by decide)
  have b := npow_gain hp (by decide : 186 < 187)
  have c := npow_one hp 186
  omega

lemma actual {d u : ℕ} (hp : 100 ≤ p) (hd : d ≤ p^12)
    (hu : u ≤ d * (2*p^160+1)) : u ≤ p^173 := by
  have a : 2*p^160+1 ≤ p^161 := by
    have b := npow_gain hp (by decide : 160 < 161)
    have c := npow_one hp 160
    omega
  exact hu.trans (npow_mul hd a rfl)

lemma spatial_growth {d d₀ k₀ u : ℕ} (hp : 100 ≤ p) (hd : d ≤ p^12)
    (hu : u ≤ d * (2*p^160+1)) (hx : d₀ ≤ p^140) (hy : k₀ ≤ p^10) :
    d + d₀ + k₀ * u ≤ p^184 := by
  have h := npow_mul hy (actual hp hd hu) (by decide : 10+173=183)
  have w := npow hp (by decide : 12 ≤ 183)
  have v := npow hp (by decide : 140 ≤ 183)
  have a := npow_gain hp (by decide : 183 < 184)
  omega

end FourTerm
