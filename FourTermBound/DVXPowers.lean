module

public import FourTermBound.DVXSmallBills

@[expose] public section

/-!
# A calculus of sizes: numbers between zero and a power of the budget

Written by Claude (step C7 for `SampleContacts`, layer B of the final step).
`Pw β k x` says that `0 ≤ x ≤ β^k`. For `100 ≤ β` such statements pass to sums
(the exponent grows by one), products (the exponents add) and powers (the
exponent is multiplied). The exponents are closed natural numbers that Lean
computes, so the size of a long expression in the scales is found by applying
these rules along the expression.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

/-- `x` is a number between `0` and `β^k`. -/
structure Pw (β : ℝ) (k : ℕ) (x : ℝ) : Prop where
  nonneg : 0 ≤ x
  le : x ≤ β^k

namespace Pw

variable {β x y c : ℝ} {a e : ℕ}

lemma mono (hβ : 100 ≤ β) (h : Pw β a x) (hae : a ≤ e) : Pw β e x :=
  ⟨h.nonneg,h.le.trans (pow_le_pow_right₀ (by linarith only [hβ]) hae)⟩

lemma self (hβ : 100 ≤ β) : Pw β 1 β :=
  ⟨by linarith only [hβ],by rw [pow_one]⟩

lemma self_pow (hβ : 100 ≤ β) (n : ℕ) : Pw β n (β^n) :=
  ⟨pow_nonneg (by linarith only [hβ]) n,le_rfl⟩

lemma of_le (hx0 : 0 ≤ x) (hx : x ≤ β) : Pw β 1 x :=
  ⟨hx0,by rwa [pow_one]⟩

lemma num (hβ : 100 ≤ β) (hc0 : 0 ≤ c) (hc : c ≤ 100) : Pw β 1 c :=
  ⟨hc0,by rw [pow_one]; linarith only [hβ,hc]⟩

lemma num2 (hβ : 100 ≤ β) (hc0 : 0 ≤ c) (hc : c ≤ 10000) : Pw β 2 c := by
  refine ⟨hc0,hc.trans ?_⟩
  nlinarith only [hβ]

/-- A numeral up to one hundred, with its two side conditions found by
`norm_num`. -/
lemma n1 (hβ : 100 ≤ β) {c : ℝ} (hc0 : 0 ≤ c := by norm_num) (hc : c ≤ 100 := by norm_num) :
    Pw β 1 c := num hβ hc0 hc

/-- A numeral up to ten thousand. -/
lemma n2 (hβ : 100 ≤ β) {c : ℝ} (hc0 : 0 ≤ c := by norm_num)
    (hc : c ≤ 10000 := by norm_num) : Pw β 2 c := num2 hβ hc0 hc

lemma add (hβ : 100 ≤ β) (hx : Pw β a x) (hy : Pw β e y) : Pw β (max a e + 1) (x + y) := by
  have h1 : (1:ℝ) ≤ β := by linarith only [hβ]
  have hxm : x ≤ β^(max a e) := hx.le.trans (pow_le_pow_right₀ h1 (le_max_left a e))
  have hym : y ≤ β^(max a e) := hy.le.trans (pow_le_pow_right₀ h1 (le_max_right a e))
  have hm0 : 0 ≤ β^(max a e) := pow_nonneg (by linarith only [hβ]) _
  have hmβ : 2*β^(max a e) ≤ β^(max a e)*β := by
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hβ] : (2:ℝ) ≤ β) hm0
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [pow_succ]
  linarith only [hxm,hym,hmβ]

lemma mul (hx : Pw β a x) (hy : Pw β e y) : Pw β (a + e) (x * y) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [pow_add]
  exact mul_le_mul hx.le hy.le hy.nonneg (hx.nonneg.trans hx.le)

lemma pow (hx : Pw β a x) (n : ℕ) : Pw β (a * n) (x ^ n) := by
  refine ⟨pow_nonneg hx.nonneg n,?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ hx.nonneg hx.le n

end Pw

/-- A test of the calculus and of the evaluation of its exponents. -/
lemma pw_test {β b : ℝ} (hβ : 100 ≤ β) (hb0 : 0 ≤ b) (hb : b ≤ β) :
    2*(β^7501)^52500 + ((β^7501)^35)^320 + b ≤ β^8100000000000 := by
  have hbm := Pw.self_pow hβ 7501
  have h2 : Pw β 1 (2:ℝ) := Pw.num hβ (by norm_num) (by norm_num)
  have h := ((h2.mul (hbm.pow 52500)).add hβ ((hbm.pow 35).pow 320)).add hβ (Pw.of_le hb0 hb)
  exact (h.mono hβ (by decide)).le

end DX
end FourTerm
