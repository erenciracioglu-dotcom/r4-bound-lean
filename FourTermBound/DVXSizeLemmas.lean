module

public import FourTermBound.DVXWindowRows

@[expose] public section

/-!
# Size inequalities for the factor of a window

Written by Claude (step C4 for `SampleContacts`). The inequalities between
real numbers behind the choices `M = ⌈exp(x^10000)^3⌉`, `b₂ = x^35`,
`N = ⌈exp(x^7000000)⌉` and `L = 2 x^52500` at a model budget `x`. No chart
occurs here.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

lemma pstep {x : ℝ} (hx : 100 ≤ x) {i j : ℕ} (h : i < j) : 100 * x^i ≤ x^j := by
  have h0 : (0:ℝ) ≤ x := by linarith only [hx]
  have he := mul_le_mul_of_nonneg_right hx (pow_nonneg h0 i)
  rw [← pow_succ'] at he
  exact he.trans (pow_le_pow_right₀ (by linarith only [hx]) h)

/-- The two losses of the freezing take at most half of the room. -/
lemma mesh_half {n₀ Mr W δ : ℝ} (hW : 1 ≤ W) (hn : 0 ≤ n₀) (hδ : 0 ≤ δ) (hM : W^3 ≤ Mr)
    (hδW : 68 * n₀ ≤ δ * W) : n₀ / Mr + W * (16 * n₀ / Mr) ≤ δ / 2 / W / 2 := by
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hMpos : 0 < Mr := lt_of_lt_of_le (pow_pos hW0 3) hM
  have e : n₀ / Mr + W * (16 * n₀ / Mr) = (n₀ + 16 * W * n₀) / Mr := by ring
  rw [e,div_le_iff₀ hMpos]
  have h1 : n₀ + 16 * W * n₀ ≤ 17 * W * n₀ := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hW) hn]
  have hc : δ / 2 / W / 2 * W = δ / 4 := by
    rw [div_right_comm (δ/2) W 2,div_mul_cancel₀ _ hW0.ne']
    ring
  have e2 : δ / 2 / W / 2 * W^3 = δ / 4 * W^2 := by
    calc δ / 2 / W / 2 * W^3 = (δ / 2 / W / 2 * W) * W^2 := by ring
      _ = δ / 4 * W^2 := by rw [hc]
  have h2 : 17 * W * n₀ ≤ δ / 2 / W / 2 * W^3 := by
    rw [e2]
    nlinarith only [mul_le_mul_of_nonneg_right hδW hW0.le]
  have hc0 : 0 ≤ δ / 2 / W / 2 :=
    div_nonneg (div_nonneg (div_nonneg hδ (by norm_num)) hW0.le) (by norm_num)
  exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hM hc0))

lemma exp_sub_swap (a b : ℝ) : exp (b - a) = exp (-a) * exp b := by
  rw [← exp_add]
  congr 1
  ring

lemma mesh_room {x n₀ δ : ℝ} (hx : 100 ≤ x) (hδ : 2 * exp (-(x^2/2)) ≤ δ) (hn : n₀ ≤ x) :
    68 * n₀ ≤ δ * exp (x^10000) := by
  have hy : 34 * x ≤ exp (x^10000 - x^2/2) := by
    have a1 := pstep hx (show 2 < 10000 by norm_num)
    have a2 := pstep hx (show 1 < 10000 by norm_num)
    rw [pow_one] at a2
    have a3 := add_one_le_exp (x^10000 - x^2/2)
    linarith only [a1,a2,a3,hx]
  have e : exp (x^10000 - x^2/2) = exp (-(x^2/2)) * exp (x^10000) :=
    exp_sub_swap _ _
  calc 68 * n₀ ≤ 68 * x := by linarith only [hn]
    _ ≤ 2 * exp (x^10000 - x^2/2) := by linarith only [hy]
    _ = (2 * exp (-(x^2/2))) * exp (x^10000) := by rw [e, mul_assoc]
    _ ≤ δ * exp (x^10000) := mul_le_mul_of_nonneg_right hδ (exp_pos _).le

lemma exp_neg_one_le : exp (-1) ≤ (1:ℝ)/2 := by
  have h2 : (2:ℝ) ≤ exp 1 := by
    have h := add_one_le_exp (1:ℝ)
    linarith only [h]
  rw [exp_neg,inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

/-- What is left of the room after the two losses exceeds the threshold of
the mode factor at the budget `x^35`. -/
lemma tail_small {x δ : ℝ} (hx : 100 ≤ x) (hδ : 2 * exp (-(x^2/2)) ≤ δ) :
    exp (-(2 * (x^35)^289)) ≤ δ / 2 / exp (x^10000) / 2 := by
  have e35 : (x^35)^289 = x^10115 := by rw [← pow_mul]
  have h1 : x^2/2 + x^10000 + 1 ≤ 2 * x^10115 := by
    have a1 := pstep hx (show 2 < 10115 by norm_num)
    have a2 := pstep hx (show 10000 < 10115 by norm_num)
    have a3 := pstep hx (show 0 < 10115 by norm_num)
    rw [pow_zero] at a3
    linarith only [a1,a2,a3]
  have hW : 0 < exp (x^10000) := exp_pos _
  have hA : exp (-(x^2/2) - x^10000 - 1) ≤ δ / 2 / exp (x^10000) / 2 := by
    have e : exp (-(x^2/2) - x^10000 - 1) =
        exp (-(x^2/2)) / exp (x^10000) * exp (-1) := by
      rw [sub_eq_add_neg (-(x^2/2) - x^10000) 1,exp_add,exp_sub]
    rw [e]
    have h3 : exp (-(x^2/2)) / exp (x^10000) ≤ δ / 2 / exp (x^10000) :=
      div_le_div_of_nonneg_right (by linarith only [hδ]) hW.le
    calc exp (-(x^2/2)) / exp (x^10000) * exp (-1)
        ≤ δ / 2 / exp (x^10000) * (1/2) :=
          mul_le_mul h3 exp_neg_one_le (exp_pos _).le
            (le_trans (div_nonneg (exp_pos _).le hW.le) h3)
      _ = δ / 2 / exp (x^10000) / 2 := by ring
  refine (exp_le_exp.mpr ?_).trans hA
  rw [e35]
  linarith only [h1]

lemma exp_pow_mul (y : ℝ) (c : ℕ) : exp y ^ c = exp (c * y) := (exp_nat_mul y c).symm

/-- A kept variable is long on the pieces. -/
lemma kept_long {x τ Bp Mr lenr : ℝ} (hx : 100 ≤ x) (hB : Bp ≤ x)
    (hτ : 2 * x^7000000 ≤ τ) (hM0 : 0 < Mr) (hM : Mr ≤ 2 * exp (x^10000)^3)
    (hA : exp τ * exp (-Bp) ≤ Mr^4 * lenr) : exp (x^7000000) ≤ lenr := by
  have hM4 : Mr^4 ≤ 16 * exp (x^10000)^12 := by
    have h := pow_le_pow_left₀ hM0.le hM 4
    have e : (2 * exp (x^10000)^3)^4 = 16 * exp (x^10000)^12 := by ring
    rwa [e] at h
  have h16 : (16:ℝ) ≤ exp 16 := by
    have h := add_one_le_exp (16:ℝ)
    linarith only [h]
  have e12 : exp (x^10000)^12 = exp (12 * x^10000) := by
    rw [exp_pow_mul]
    norm_num
  have a1 := pstep hx (show 10000 < 7000000 by norm_num)
  have a2 := pstep hx (show 1 < 7000000 by norm_num)
  rw [pow_one] at a2
  have a3 := pstep hx (show 0 < 7000000 by norm_num)
  rw [pow_zero] at a3
  have hkey : 16 * exp (x^10000)^12 * exp (x^7000000) ≤ exp τ * exp (-Bp) := by
    calc 16 * exp (x^10000)^12 * exp (x^7000000)
        ≤ exp 16 * exp (12 * x^10000) * exp (x^7000000) := by
          rw [e12]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h16 (exp_pos _).le) (exp_pos _).le
      _ = exp (16 + 12 * x^10000 + x^7000000) := by rw [exp_add,exp_add]
      _ ≤ exp (τ + -Bp) := exp_le_exp.mpr (by linarith only [hτ,hB,a1,a2,a3])
      _ = exp τ * exp (-Bp) := exp_add _ _
  have hfin : Mr^4 * exp (x^7000000) ≤ Mr^4 * lenr :=
    ((mul_le_mul_of_nonneg_right hM4 (exp_pos _).le).trans hkey).trans hA
  exact le_of_mul_le_mul_left hfin (pow_pos hM0 4)

lemma level_one {A W mr Mr : ℝ} (hA : 101 ≤ A) (hm : mr ≤ A)
    (hM0 : 0 ≤ Mr) (hM : Mr ≤ 2 * W^3) : mr * (2 * Mr^4) ≤ A^2 * W^12 := by
  have hM4 : Mr^4 ≤ 16 * W^12 := by
    have h := pow_le_pow_left₀ hM0 hM 4
    have e : (2 * W^3)^4 = 16 * W^12 := by ring
    rwa [e] at h
  have hW12 : 0 ≤ W^12 := by positivity
  have hA0 : (0:ℝ) ≤ A := by linarith only [hA]
  calc mr * (2 * Mr^4) ≤ A * (2 * (16 * W^12)) :=
        mul_le_mul hm (by linarith only [hM4]) (by positivity) hA0
    _ = (32 * A) * W^12 := by ring
    _ ≤ (A * A) * W^12 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith only [hA]) hA0) hW12
    _ = A^2 * W^12 := by ring

lemma level_two {A W mr Mr : ℝ} (hA : 101 ≤ A) (hm0 : 0 ≤ mr) (hm : mr ≤ A)
    (hM0 : 0 ≤ Mr) (hM : Mr ≤ 2 * W^3) :
    2 * mr^2 * (2 * Mr^4)^2 ≤ A^4 * W^24 := by
  have hM4 : Mr^4 ≤ 16 * W^12 := by
    have h := pow_le_pow_left₀ hM0 hM 4
    have e : (2 * W^3)^4 = 16 * W^12 := by ring
    rwa [e] at h
  have h1 : mr^2 ≤ A^2 := pow_le_pow_left₀ hm0 hm 2
  have h2 : (2 * Mr^4)^2 ≤ (32 * W^12)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hM4]) 2
  have hA2 : (2048:ℝ) ≤ A^2 := by nlinarith only [hA]
  calc 2 * mr^2 * (2 * Mr^4)^2 ≤ 2 * A^2 * (32 * W^12)^2 :=
        mul_le_mul (by linarith only [h1]) h2 (by positivity) (by positivity)
    _ = (2048 * A^2) * W^24 := by ring
    _ ≤ (A^2 * A^2) * W^24 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hA2 (sq_nonneg A)) (by positivity)
    _ = A^4 * W^24 := by ring

/-- The level `2 x^52500` pays for the square of a modulus. -/
lemma level_q {x qr : ℝ} (hx : 100 ≤ x) (hq0 : 0 ≤ qr) (hq : qr ≤ exp (x^10000)) :
    exp ((x^35)^1500) * qr^2 ≤ exp (2 * x^52500) := by
  have e : (x^35)^1500 = x^52500 := by rw [← pow_mul]
  rw [e]
  have h2 : qr^2 ≤ exp (x^10000)^2 := pow_le_pow_left₀ hq0 hq 2
  have e2 : exp (x^10000)^2 = exp (2 * x^10000) := by
    rw [exp_pow_mul]
    norm_num
  have a1 := pstep hx (show 10000 < 52500 by norm_num)
  have a3 := pstep hx (show 0 < 52500 by norm_num)
  rw [pow_zero] at a3
  calc exp (x^52500) * qr^2 ≤ exp (x^52500) * exp (2 * x^10000) :=
        mul_le_mul_of_nonneg_left (h2.trans_eq e2) (exp_pos _).le
    _ = exp (x^52500 + 2 * x^10000) := (exp_add _ _).symm
    _ ≤ exp (2 * x^52500) := exp_le_exp.mpr (by linarith only [a1,a3])

/-- The level `2 x^52500` pays for the ratio of the sides. -/
lemma level_m {x mr Mr : ℝ} (hx : 100 ≤ x) (hm : mr ≤ x) (hM0 : 0 ≤ Mr)
    (hM : Mr ≤ 2 * exp (x^10000)^3) :
    mr * (2 * Mr^4) * exp ((x^35)^1500) ≤ exp (2 * x^52500) := by
  have e : (x^35)^1500 = x^52500 := by rw [← pow_mul]
  rw [e]
  have hA : (101:ℝ) ≤ exp x := by
    have h := add_one_le_exp x
    linarith only [h,hx]
  have hmA : mr ≤ exp x := by
    have h := add_one_le_exp x
    linarith only [h,hm]
  have h1 := level_one hA hmA hM0 hM
  have e2 : exp x ^ 2 * exp (x^10000) ^ 12 = exp (2 * x + 12 * x^10000) := by
    rw [exp_pow_mul,exp_pow_mul,← exp_add]
    norm_num
  rw [e2] at h1
  have a1 := pstep hx (show 10000 < 52500 by norm_num)
  have a3 := pstep hx (show 0 < 52500 by norm_num)
  rw [pow_zero] at a3
  have a2 := pstep hx (show 1 < 52500 by norm_num)
  rw [pow_one] at a2
  calc mr * (2 * Mr^4) * exp (x^52500)
      ≤ exp (2 * x + 12 * x^10000) * exp (x^52500) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (2 * x + 12 * x^10000 + x^52500) := (exp_add _ _).symm
    _ ≤ exp (2 * x^52500) := exp_le_exp.mpr (by linarith only [a1,a2,a3])

/-- The level `2 x^52500` pays for the square of the ratio of the sides. -/
lemma level_sq {x mr Mr : ℝ} (hx : 100 ≤ x) (hm0 : 0 ≤ mr) (hm : mr ≤ x) (hM0 : 0 ≤ Mr)
    (hM : Mr ≤ 2 * exp (x^10000)^3) :
    2 * mr^2 * (2 * Mr^4)^2 * exp ((x^35)^1500) ≤ exp (2 * x^52500) := by
  have e : (x^35)^1500 = x^52500 := by rw [← pow_mul]
  rw [e]
  have hA : (101:ℝ) ≤ exp x := by
    have h := add_one_le_exp x
    linarith only [h,hx]
  have hmA : mr ≤ exp x := by
    have h := add_one_le_exp x
    linarith only [h,hm]
  have h1 := level_two hA hm0 hmA hM0 hM
  have e2 : exp x ^ 4 * exp (x^10000) ^ 24 = exp (4 * x + 24 * x^10000) := by
    rw [exp_pow_mul,exp_pow_mul,← exp_add]
    norm_num
  rw [e2] at h1
  have a1 := pstep hx (show 10000 < 52500 by norm_num)
  have a3 := pstep hx (show 0 < 52500 by norm_num)
  rw [pow_zero] at a3
  have a2 := pstep hx (show 1 < 52500 by norm_num)
  rw [pow_one] at a2
  calc 2 * mr^2 * (2 * Mr^4)^2 * exp (x^52500)
      ≤ exp (4 * x + 24 * x^10000) * exp (x^52500) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (4 * x + 24 * x^10000 + x^52500) := (exp_add _ _).symm
    _ ≤ exp (2 * x^52500) := exp_le_exp.mpr (by linarith only [a1,a2,a3])

end DX
end FourTerm
