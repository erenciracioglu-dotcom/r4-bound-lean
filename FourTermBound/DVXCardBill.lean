module

public import FourTermBound.DVXSmallBills

@[expose] public section

/-!
# The bill of the number of site maps, and three monotone steps

Written by Claude (step C7 for `SampleContacts`, layer A of the final step).
Statements between numbers only.

* `card_bill`: the bound for the number of site maps in the conclusion of
  `window_contacts` is at most the exponential of a sum of its sizes;
* `dim_three`, `dim_den`: two conditions of `window_contacts` that contain the
  dimension of the frozen problem follow from the same conditions with a
  bound for that dimension;
* `gain_mono`: the lower bound for the probability is monotone in the price;
* `div_mono_den`: a quotient is monotone in its denominator;
* `partnerScale_nonneg`: the comparison scale of the partner models is not
  negative.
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

lemma mul_exp_le {a b α β : ℝ} (ha : a ≤ exp α) (hb : b ≤ exp β) (hb0 : 0 ≤ b) :
    a*b ≤ exp (α+β) := by
  rw [exp_add]
  exact mul_le_mul ha hb hb0 (exp_pos _).le

lemma pow_exp_le {a α Dm : ℝ} {n : ℕ} (ha0 : 0 ≤ a) (ha : a ≤ exp α) (hα : 0 ≤ α)
    (hn : (n:ℝ) ≤ Dm) : a^n ≤ exp (Dm*α) := by
  have h1 : a^n ≤ (exp α)^n := pow_le_pow_left₀ ha0 ha n
  rw [← Real.exp_nat_mul] at h1
  exact h1.trans (exp_monotone (mul_le_mul_of_nonneg_right hn hα))

/-- The bound for the number of site maps in the conclusion of
`window_contacts`, as the exponential of a sum of sizes. -/
theorem card_bill {Bt X Dm Kc LN τB : ℝ} {Dn kc Nm pr : ℕ}
    (hBt : 0 ≤ Bt) (hX : 0 ≤ X) (hDn : (Dn:ℝ) ≤ Dm) (hkc : (kc:ℝ) ≤ exp Kc) (hKc : 0 ≤ Kc)
    (hNm : (Nm:ℝ) ≤ exp LN) (hLN : 0 ≤ LN) (hpr : (pr:ℝ) ≤ exp τB) :
    (((⌊exp Bt⌋₊ + 1) * ((2 * ⌈exp X⌉₊ + 1) ^ (Dn * Dn) * 2 ^ Dn *
      ((1 + kc * Nm) ^ Dn * pr)) : ℕ) : ℝ) ≤
      exp (Bt + 1 + ((X + 3) * (Dm * Dm) + Dm + (Dm * (1 + Kc + LN) + τB))) := by
  have h2e : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have hDn0 : (0:ℝ) ≤ Dn := Nat.cast_nonneg _
  have hDm0 : 0 ≤ Dm := hDn0.trans hDn
  have hk0 : (0:ℝ) ≤ kc := Nat.cast_nonneg _
  have hN0 : (0:ℝ) ≤ Nm := Nat.cast_nonneg _
  have hpr0 : (0:ℝ) ≤ pr := Nat.cast_nonneg _
  have hfl0 : (0:ℝ) ≤ ((⌊exp Bt⌋₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hce0 : (0:ℝ) ≤ ((⌈exp X⌉₊ : ℕ) : ℝ) := Nat.cast_nonneg _
  have hf1 : ((⌊exp Bt⌋₊ : ℕ) : ℝ) + 1 ≤ exp (Bt + 1) := by
    have hfl : ((⌊exp Bt⌋₊ : ℕ) : ℝ) ≤ exp Bt := Nat.floor_le (exp_pos _).le
    have h1 : 1 ≤ exp Bt := one_le_exp hBt
    rw [exp_add]
    have hm := mul_le_mul_of_nonneg_left h2e (exp_pos Bt).le
    linarith only [hfl,h1,hm]
  have hf2 : 2 * ((⌈exp X⌉₊ : ℕ) : ℝ) + 1 ≤ exp (X + 3) := by
    have hc : ((⌈exp X⌉₊ : ℕ) : ℝ) ≤ exp X + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
    have h1 : 1 ≤ exp X := one_le_exp hX
    have h8 : (8:ℝ) ≤ exp 3 := by
      have e : exp 3 = exp 1 * exp 1 * exp 1 := by
        rw [← exp_add,← exp_add]
        norm_num
      rw [e]
      have h4 : (4:ℝ) ≤ exp 1 * exp 1 := by nlinarith only [h2e]
      nlinarith only [h2e,h4]
    rw [exp_add]
    have hm := mul_le_mul_of_nonneg_left h8 (exp_pos X).le
    linarith only [hc,h1,hm]
  have hp2 : (2 * ((⌈exp X⌉₊ : ℕ) : ℝ) + 1)^(Dn*Dn) ≤ exp (Dm*Dm*(X+3)) := by
    apply pow_exp_le (by linarith only [hce0]) hf2 (by linarith only [hX])
    rw [Nat.cast_mul]
    exact mul_le_mul hDn hDn hDn0 hDm0
  have hp3 : (2:ℝ)^Dn ≤ exp (Dm*1) := pow_exp_le (by norm_num) h2e (by norm_num) hDn
  have hkN0 : 0 ≤ (kc:ℝ) * Nm := mul_nonneg hk0 hN0
  have hf4 : 1 + (kc:ℝ) * Nm ≤ exp (1 + Kc + LN) := by
    have hm : (kc:ℝ) * Nm ≤ exp Kc * exp LN := mul_le_mul hkc hNm hN0 (exp_pos _).le
    have a1 := one_le_exp hKc
    have a2 := one_le_exp hLN
    have h1 : 1 ≤ exp Kc * exp LN := by nlinarith only [a1,a2]
    have e : exp (1 + Kc + LN) = exp 1 * (exp Kc * exp LN) := by
      rw [← exp_add,← exp_add]
      congr 1
      ring
    rw [e]
    have hm2 := mul_le_mul_of_nonneg_right h2e (by linarith only [h1] : (0:ℝ) ≤ exp Kc * exp LN)
    linarith only [hm,h1,hm2]
  have hp4 : (1 + (kc:ℝ) * Nm)^Dn ≤ exp (Dm*(1 + Kc + LN)) :=
    pow_exp_le (by linarith only [hkN0]) hf4 (by linarith only [hKc,hLN]) hDn
  have h2n0 : (0:ℝ) ≤ (2:ℝ)^Dn := pow_nonneg (by norm_num) _
  have h4n0 : (0:ℝ) ≤ (1 + (kc:ℝ) * Nm)^Dn := pow_nonneg (by linarith only [hkN0]) _
  have h1n0 : (0:ℝ) ≤ (2 * ((⌈exp X⌉₊ : ℕ) : ℝ) + 1)^(Dn*Dn) :=
    pow_nonneg (by linarith only [hce0]) _
  have hA := mul_exp_le hp4 hpr hpr0
  have hB := mul_exp_le hp2 hp3 h2n0
  have hC := mul_exp_le hB hA (mul_nonneg h4n0 hpr0)
  have hD := mul_exp_le hf1 hC (mul_nonneg (mul_nonneg h1n0 h2n0) (mul_nonneg h4n0 hpr0))
  have hcast : (((⌊exp Bt⌋₊ + 1) * ((2 * ⌈exp X⌉₊ + 1) ^ (Dn * Dn) * 2 ^ Dn *
      ((1 + kc * Nm) ^ Dn * pr)) : ℕ) : ℝ) =
      (((⌊exp Bt⌋₊ : ℕ) : ℝ) + 1) * ((2 * ((⌈exp X⌉₊ : ℕ) : ℝ) + 1) ^ (Dn * Dn) * (2:ℝ) ^ Dn *
        ((1 + (kc:ℝ) * Nm) ^ Dn * pr)) := by
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
  rw [hcast]
  refine hD.trans (exp_monotone (le_of_eq ?_))
  ring

/-- The condition `hR3` of `window_contacts` from the same condition with a
bound for the dimension. -/
lemma dim_three {Dn : ℕ} {Dm Bd Ls Lz Rg : ℝ} (hD : (Dn:ℝ) ≤ Dm) (hBd : 0 ≤ Bd)
    (h : Bd + (11*(12*Bd) + (2*Dm*(11*(12*Bd)) + (3*Ls + Lz + 1)) + 1) ≤ Rg) :
    Bd + (11*(12*Bd) + (2*(Dn:ℝ)*(11*(12*Bd)) + (3*Ls + Lz + 1)) + 1) ≤ Rg := by
  have h1 : 2*(Dn:ℝ)*(11*(12*Bd)) ≤ 2*Dm*(11*(12*Bd)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hD]) (by linarith only [hBd])
  linarith only [h1,h]

/-- The exponent of the conditions `hcapN` and `hdenN` of `window_contacts` is
monotone in the dimension. -/
lemma dim_den {Dn : ℕ} {Dm Bd Ls b Bt : ℝ} (hD : (Dn:ℝ) ≤ Dm) (hBd : 0 ≤ Bd) (hLs : 0 ≤ Ls) :
    2*b + 1 + (4*(Dn:ℝ)*(11*(12*Bd)) + (Dn:ℝ)*Ls) + Bt ≤
      2*b + 1 + (4*Dm*(11*(12*Bd)) + Dm*Ls) + Bt := by
  have h1 : 4*(Dn:ℝ)*(11*(12*Bd)) ≤ 4*Dm*(11*(12*Bd)) :=
    mul_le_mul_of_nonneg_right (by linarith only [hD]) (by linarith only [hBd])
  have h2 : (Dn:ℝ)*Ls ≤ Dm*Ls := mul_le_mul_of_nonneg_right hD hLs
  linarith only [h1,h2]

/-- The lower bound for the probability is monotone in the price. -/
lemma gain_mono {X lc pb pr : ℝ} (hX : 0 ≤ X) (hp : pr ≤ pb) :
    X * exp (-lc)/2 * exp (-pb)/2 ≤ X * exp (-lc)/2 * exp (-pr)/2 := by
  have he : exp (-pb) ≤ exp (-pr) := exp_monotone (neg_le_neg hp)
  have hc0 : 0 ≤ X * exp (-lc)/2 := div_nonneg (mul_nonneg hX (exp_pos _).le) (by norm_num)
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he hc0) (by norm_num)

/-- A quotient by sixteen times a constant is monotone in the constant. -/
lemma div_mono_den {θ a b : ℝ} (hθ : 0 ≤ θ) (ha : 0 < a) (hab : a ≤ b) :
    θ/(16*b) ≤ θ/(16*a) := by
  have h5 := one_div_le_one_div_of_le (by linarith only [ha] : (0:ℝ) < 16*a)
    (by linarith only [hab] : 16*a ≤ 16*b)
  rw [div_eq_mul_one_div θ (16*b),div_eq_mul_one_div θ (16*a)]
  exact mul_le_mul_of_nonneg_left h5 hθ

/-- The comparison scale of the partner models is not negative. -/
lemma partnerScale_nonneg {n : ℕ} {s g b₀ : ℝ} (hs : 0 ≤ s) (hg : 0 ≤ g) (hb : 0 ≤ b₀) :
    0 ≤ partnerScale n s g b₀ := by
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have hl : 0 ≤ partnerLevel n s g b₀ := by
    unfold partnerLevel
    have h1 := mul_nonneg hn hs
    have h2 := pow_nonneg hb 23
    linarith only [h1,h2,hs,hg]
  have hnet : 0 ≤ partnerNet n s g b₀ := by
    unfold partnerNet
    linarith only [hl,hg]
  have he : 0 ≤ partnerEta n s g b₀ := by
    unfold partnerEta
    have h1 := mul_nonneg (by linarith only [hn] : (0:ℝ) ≤ 6+18*n) hnet
    linarith only [h1,hl,hg]
  unfold partnerScale
  linarith only [he,hn]

end DX
end FourTerm
