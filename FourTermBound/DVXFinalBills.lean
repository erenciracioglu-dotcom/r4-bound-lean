module

public import FourTermBound.DVXSmallBills

@[expose] public section

/-!
# The conditions of the final sizes that are not comparisons of powers

Written by Claude (step C7 for `SampleContacts`, layer B of the final step).
Statements between real numbers only. Each is one condition of `FinalSizes`
in an abstract form, proved from the inequalities between exponents that the
choice of the scales provides.

* `two_exp_neg`, `four_exp_neg`, `bm_room`: for the conditions `cut` and `win`;
* `gain_ge`: the lower bound for the probability is at least
  `exp (-(t + lc + pb)) / 8`;
* `card_ok`: the condition `card`;
* `count_ok`: the condition `L2_count`;
* `ceil_exp_le`: the ceiling of an exponential, for `lists_le`;
* `loss_ok`, `ls_loss_ok`, `ls_moduli_ok`: the conditions `loss`, `Ls_loss`,
  `Ls_moduli`;
* `prob_ok`: the condition `prob`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

/-- `2 exp (-x) ≤ exp (-y)` when `y + 1 ≤ x`. -/
lemma two_exp_neg {x y : ℝ} (h : y + 1 ≤ x) : 2*exp (-x) ≤ exp (-y) := by
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h3 : exp 1 * exp (-x) ≤ exp (-y) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [h])
  have hm := mul_le_mul_of_nonneg_right h2 (exp_pos (-x)).le
  linarith only [h3,hm]

/-- `4 exp (-x) ≤ exp (-y)` when `y + 2 ≤ x`. -/
lemma four_exp_neg {x y : ℝ} (h : y + 2 ≤ x) : 4*exp (-x) ≤ exp (-y) := by
  have h1 := two_exp_neg (x := x) (y := x - 1) (by linarith only)
  have h2 := two_exp_neg (x := x - 1) (y := y) (by linarith only [h])
  linarith only [h1,h2]

/-- Half of the square of the scale of section two is far above the
fourteenth power of the budget. -/
lemma bm_room {β : ℝ} (hβ : 100 ≤ β) : β^14 + 2 ≤ (β^7501)^2/2 := by
  have h1 : (1:ℝ) ≤ β := by linarith only [hβ]
  have h0 : (0:ℝ) ≤ β := by linarith only [hβ]
  have e : (β^7501)^2 = β^14 * β^14988 := by
    rw [← pow_mul,← pow_add]
  have hs : β ≤ β^14988 := le_self_pow₀ h1 (by norm_num)
  have h14 : 1 ≤ β^14 := one_le_pow₀ h1
  have hm : β^14 * 100 ≤ β^14 * β^14988 :=
    mul_le_mul_of_nonneg_left (hβ.trans hs) (by linarith only [h14])
  rw [e]
  linarith only [hm,h14]

/-- The lower bound for the probability is at least `exp (-(t + lc + pb)) / 8`. -/
lemma gain_ge {t lc pb ε : ℝ} (hε : 4*ε ≤ exp (-t)) :
    exp (-(t + lc + pb))/8 ≤ (exp (-t) - 2*ε) * exp (-lc)/2 * exp (-pb)/2 := by
  have e : exp (-(t + lc + pb)) = exp (-t) * (exp (-lc) * exp (-pb)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have hac : 0 ≤ exp (-lc) * exp (-pb) := mul_nonneg (exp_pos _).le (exp_pos _).le
  have hm : 0 ≤ (exp (-t)/2 - 2*ε) * (exp (-lc) * exp (-pb)) :=
    mul_nonneg (by linarith only [hε]) hac
  rw [e]
  nlinarith only [hm]

/-- The condition `card` of the final sizes. -/
lemma card_ok {Cc W G : ℝ} (hW : W ≤ Cc) (hC : 100 ≤ Cc) (hG : exp (-W)/8 ≤ G) :
    exp Cc * (2*exp (-(3*(Cc+1)))) < G := by
  have e1 : exp Cc * exp (-(3*(Cc+1))) = exp (-W) * exp (-(2*Cc+3-W)) := by
    rw [← exp_add,← exp_add]
    congr 1
    ring
  have e : exp Cc * (2*exp (-(3*(Cc+1)))) = 2*(exp (-W) * exp (-(2*Cc+3-W))) := by
    rw [← e1]
    ring
  have h100 : exp (-(2*Cc+3-W)) * 101 ≤ 1 := by
    have h1 : exp (-(2*Cc+3-W)) ≤ exp (-(100:ℝ)) := exp_monotone (by linarith only [hW,hC])
    have h2 : (101:ℝ) ≤ exp 100 := by linarith only [add_one_le_exp (100:ℝ)]
    have h3 : exp (-(100:ℝ)) * exp 100 = 1 := by
      rw [← exp_add]
      norm_num
    have h4 := mul_le_mul_of_nonneg_left h2 (exp_pos (-(100:ℝ))).le
    have h5 := mul_le_mul_of_nonneg_right h1 (by norm_num : (0:ℝ) ≤ 101)
    linarith only [h3,h4,h5]
  have hWp : 0 < exp (-W) := exp_pos _
  have hm := mul_le_mul_of_nonneg_left h100 hWp.le
  rw [e]
  nlinarith only [hm,hWp,hG]

/-- The condition `L2_count` of the final sizes. -/
lemma count_ok {b L2 : ℝ} (h : 4*b + b^10 ≤ L2) :
    2*b*exp (b + (b^10 + b)) ≤ exp L2 := by
  have h1 : 2*b ≤ exp (2*b) := by linarith only [add_one_le_exp (2*b)]
  have h2 : exp (2*b) * exp (b + (b^10 + b)) ≤ exp L2 := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [h])
  exact (mul_le_mul_of_nonneg_right h1 (exp_pos _).le).trans h2

/-- The ceiling of an exponential. -/
lemma ceil_exp_le {x : ℝ} (hx : 0 ≤ x) : ((⌈exp x⌉₊ : ℕ) : ℝ) ≤ exp (x + 1) := by
  have hc : ((⌈exp x⌉₊ : ℕ) : ℝ) ≤ exp x + 1 := (Nat.ceil_lt_add_one (exp_pos _).le).le
  have h1 : 1 ≤ exp x := one_le_exp hx
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  rw [exp_add]
  have hm := mul_le_mul_of_nonneg_left h2 (exp_pos x).le
  linarith only [hc,h1,hm]

/-- The condition `loss` of the final sizes. -/
lemma loss_ok {b Lc x5 Lq M : ℝ} (hb : 0 ≤ b) (hLc : 0 ≤ Lc)
    (hLq : 2*Lc + x5 + b + 272 ≤ Lq) (hM : exp Lq ≤ M) :
    b/M + exp Lc*(16*b/M) ≤ exp (-x5)/(16*exp Lc) := by
  have hM0 : 0 < M := (exp_pos _).trans_le hM
  have hA1 : 1 ≤ exp Lc := one_le_exp hLc
  have hA0 : 0 < exp Lc := exp_pos _
  have h16 : 0 < 16*exp Lc := by linarith only [hA0]
  have hkey : b*(1 + 16*exp Lc)*(16*exp Lc) ≤ exp (-x5)*M := by
    have h1 : b*(1 + 16*exp Lc)*(16*exp Lc) ≤ 272*b*(exp Lc*exp Lc) := by
      have hbA : 0 ≤ b*exp Lc := mul_nonneg hb hA0.le
      have h17 : b*exp Lc*(1 + 16*exp Lc) ≤ b*exp Lc*(17*exp Lc) :=
        mul_le_mul_of_nonneg_left (by linarith only [hA1]) hbA
      nlinarith only [h17]
    have h2 : 272*b ≤ exp (b + 272) := by
      have hb1 : b + 1 ≤ exp b := add_one_le_exp b
      have h273 : (273:ℝ) ≤ exp 272 := by linarith only [add_one_le_exp (272:ℝ)]
      rw [exp_add]
      have hmm := mul_le_mul hb1 h273 (by norm_num) (exp_pos b).le
      nlinarith only [hmm,hb]
    have h3 : exp (b + 272) * (exp Lc*exp Lc) ≤ exp (-x5)*exp Lq := by
      rw [← exp_add,← exp_add,← exp_add]
      exact exp_monotone (by linarith only [hLq])
    have h4 : 272*b*(exp Lc*exp Lc) ≤ exp (b + 272)*(exp Lc*exp Lc) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hA0.le hA0.le)
    have h5 : exp (-x5)*exp Lq ≤ exp (-x5)*M := mul_le_mul_of_nonneg_left hM (exp_pos _).le
    linarith only [h1,h4,h3,h5]
  have e : b/M + exp Lc*(16*b/M) = b*(1 + 16*exp Lc)/M := by ring
  rw [e,div_le_iff₀ hM0,div_mul_eq_mul_div,le_div_iff₀ h16]
  exact hkey

/-- The condition `Ls_loss` of the final sizes. -/
lemma ls_loss_ok {Ls x5 Lc : ℝ} (h : x5 + Lc + 16 ≤ Ls) :
    exp (-Ls) ≤ exp (-x5)/(16*exp Lc) := by
  have hA0 : 0 < exp Lc := exp_pos _
  have h16 : 0 < 16*exp Lc := by linarith only [hA0]
  rw [le_div_iff₀ h16]
  have h17 : (16:ℝ) ≤ exp 16 := by linarith only [add_one_le_exp (16:ℝ)]
  have h1 : exp (-Ls) * (exp 16 * exp Lc) ≤ exp (-x5) := by
    rw [← exp_add,← exp_add]
    exact exp_monotone (by linarith only [h])
  have h2 : exp (-Ls) * (16 * exp Lc) ≤ exp (-Ls) * (exp 16 * exp Lc) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h17 hA0.le) (exp_pos _).le
  exact h2.trans h1

/-- The condition `Ls_moduli` of the final sizes. -/
lemma ls_moduli_ok {rm Lq Ls : ℝ} (hLq : 0 ≤ Lq) (h : rm + 4*(Lq + 1) ≤ Ls) :
    exp rm * ((⌈exp Lq⌉₊ : ℕ) : ℝ)^4 ≤ exp Ls := by
  have hc := ceil_exp_le hLq
  have h4 : ((⌈exp Lq⌉₊ : ℕ) : ℝ)^4 ≤ exp (Lq + 1)^4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hc 4
  have e : exp (Lq + 1)^4 = exp (4*(Lq+1)) := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [e] at h4
  have h1 : exp rm * exp (4*(Lq+1)) ≤ exp Ls := by
    rw [← exp_add]
    exact exp_monotone h
  exact (mul_le_mul_of_nonneg_left h4 (exp_pos _).le).trans h1

/-- The condition `prob` of the final sizes. -/
lemma prob_ok {fB W c3 g K5 x5 : ℝ} (hc3 : exp (-W)/8 ≤ c3) (hg : K5 + x5 + W + 600 ≤ g)
    (hf : W + 16 ≤ fB) :
    exp (-fB) ≤ c3 - exp K5*(4*exp (-g))/(exp (-x5)/8) := by
  have hθ : 0 < exp (-x5)/8 := div_pos (exp_pos _) (by norm_num)
  have hT : exp K5*(4*exp (-g))/(exp (-x5)/8) ≤ exp (-W)/16 := by
    rw [div_le_iff₀ hθ]
    have h601 : (512:ℝ) ≤ exp 600 := by linarith only [add_one_le_exp (600:ℝ)]
    have h1 : exp 600 * (exp K5 * exp (-g)) ≤ exp (-W) * exp (-x5) := by
      rw [← exp_add,← exp_add,← exp_add]
      exact exp_monotone (by linarith only [hg])
    have hpos : 0 ≤ exp K5 * exp (-g) := mul_nonneg (exp_pos _).le (exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h601 hpos
    nlinarith only [h1,h2]
  have h17 : (16:ℝ) ≤ exp 16 := by linarith only [add_one_le_exp (16:ℝ)]
  have h3 : exp 16 * exp (-fB) ≤ exp (-W) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [hf])
  have h4 := mul_le_mul_of_nonneg_right h17 (exp_pos (-fB)).le
  linarith only [hc3,hT,h3,h4]

end DX
end FourTerm
