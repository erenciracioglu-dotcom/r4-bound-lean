module

public import FourTermBound.DVXTestMix

@[expose] public section

/-!
# The size bill for the slice estimate at order three

Written by Claude (step C2 for `SampleContacts`). Explicit sizes for
`mix_uniform` and `test_mix`, and the numerical inequalities between them. All
of them hold for `b ≥ 10^600`, which follows from `100 ≤ B p`. Inequalities
with large exponents are first proved for abstract real numbers, so that no
tactic has to look inside a large power.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

open Grid DJ
open scoped ComplexConjugate

/-- A chart scale that is at least 100 is at least `10^600`. -/
lemma chart_huge {p : ℕ} (h : 100 ≤ B p) : (10:ℝ)^600 ≤ B p := by
  unfold B at h ⊢
  have hp : 2 ≤ p := by
    by_contra hlt
    have hp1 : p ≤ 1 := by omega
    have hle : (p:ℝ)^(10^14 : ℕ) ≤ 1 :=
      pow_le_one₀ (Nat.cast_nonneg p) (by exact_mod_cast hp1)
    linarith only [h,hle]
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast hp
  calc (10:ℝ)^600 ≤ ((2:ℝ)^4)^600 := pow_le_pow_left₀ (by norm_num) (by norm_num) 600
    _ = (2:ℝ)^(4*600) := (pow_mul 2 4 600).symm
    _ ≤ (2:ℝ)^(10^14 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    _ ≤ (p:ℝ)^(10^14 : ℕ) := pow_le_pow_left₀ (by norm_num) h2 _

/-- The local tests at order three: a test with a data bound along an orbit. -/
def LocalTest (m : ℕ) (l : ℝ) (χ : Pt m → ℂ) : Prop :=
  ∃ (d k : ℕ) (F : Test d k) (g : Orbit m d k), Data F l ∧
    ∀ z, χ z = ((g.test F z : ℝ) : ℂ)

variable {b : ℝ}

lemma huge_ge (hb : (10:ℝ)^600 ≤ b) : (10:ℝ)^4 ≤ b :=
  (pow_le_pow_right₀ (by norm_num) (by norm_num)).trans hb

lemma step_pow (hb1 : 1 ≤ b) {c₀ : ℝ} (hc : c₀ ≤ b) {n m : ℕ} (h : n + 1 ≤ m) :
    c₀ * b^n ≤ b^m := by
  have hb0 : 0 ≤ b := le_trans zero_le_one hb1
  calc c₀ * b^n ≤ b * b^n := mul_le_mul_of_nonneg_right hc (pow_nonneg hb0 n)
    _ = b^(n+1) := (pow_succ' b n).symm
    _ ≤ b^m := pow_le_pow_right₀ hb1 h

lemma four_pow_le (n : ℕ) : (4:ℝ)^n ≤ exp (3*n) := by
  have h43 : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp (3:ℝ)]
  calc (4:ℝ)^n ≤ (exp 3)^n := pow_le_pow_left₀ (by norm_num) h43 n
    _ = exp (3*n) := by
        rw [← exp_nat_mul]
        congr 1
        ring

lemma two_pow_le (n : ℕ) : (2:ℝ)^n ≤ exp n := by
  have h21 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  calc (2:ℝ)^n ≤ (exp 1)^n := pow_le_pow_left₀ (by norm_num) h21 n
    _ = exp n := by rw [← exp_nat_mul,mul_one]

lemma exp_three (x y z : ℝ) : exp x * (exp y * exp z) = exp (x + y + z) := by
  rw [exp_add,exp_add]
  ring

lemma exp_four (x y z v : ℝ) : exp x * (exp y * exp z * exp v) = exp (x + y + z + v) := by
  rw [exp_add,exp_add,exp_add]
  ring

lemma bill_self (hb : (10:ℝ)^600 ≤ b) : b ≤ b^49 :=
  le_self_pow₀ (le_trans (by norm_num) (huge_ge hb)) (by norm_num)

lemma bill_c (hb : (10:ℝ)^600 ≤ b) : (10:ℝ)^600 ≤ b^49 := hb.trans (bill_self hb)

lemma theta_core (n : ℕ) {x y : ℝ} (h : y + 1 ≤ x) : exp (-x) < (4:ℝ)^n * exp (-y) := by
  have h3 : (1:ℝ) ≤ (4:ℝ)^n := one_le_pow₀ (by norm_num)
  calc exp (-x) < exp (-y) := exp_lt_exp.mpr (by linarith only [h])
    _ = 1 * exp (-y) := (one_mul _).symm
    _ ≤ (4:ℝ)^n * exp (-y) := mul_le_mul_of_nonneg_right h3 (exp_pos _).le

/-- The quietness rate beats the loss of the inverse theorem at `c = b^49`.
No strict inequality between two large powers is stated on the way: for real
numbers, reducing such a statement makes Lean evaluate the powers. -/
lemma bill_theta (n : ℕ) (hb : (10:ℝ)^600 ≤ b) :
    exp (-(b^9000)) < (4:ℝ)^n * exp (-((b^49)^172)) := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have hz : (b^49)^172 ≤ b^8999 :=
    (pow_mul b 49 172).symm.trans_le (pow_le_pow_right₀ hb1 (by norm_num))
  have h2 : 2 * b^8999 ≤ b^9000 := step_pow hb1 (le_trans (by norm_num) h4) (by norm_num)
  have h1' : (1:ℝ) ≤ b^8999 := one_le_pow₀ hb1
  exact theta_core n (by linarith only [hz,h2,h1'])

lemma rho_core {n : ℕ} {X Y : ℝ} (h : 384*(n:ℝ) + 1 + 32*X ≤ Y/16) :
    ((4:ℝ)^n)^128 * (2 * exp (-Y/16)) ≤ (exp (-(2*X)))^16 := by
  have h1 : ((4:ℝ)^n)^128 ≤ exp (384*n) := by
    calc ((4:ℝ)^n)^128 ≤ (exp (3*n))^128 :=
          pow_le_pow_left₀ (by positivity) (four_pow_le n) 128
      _ = exp (384*n) := by
          rw [← exp_nat_mul]
          congr 1
          push_cast
          ring
  have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h3 : (exp (-(2*X)))^16 = exp (-(32*X)) := by
    rw [← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3]
  calc ((4:ℝ)^n)^128 * (2 * exp (-Y/16))
      ≤ exp (384*n) * (exp 1 * exp (-Y/16)) :=
        mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 (exp_pos _).le) (by positivity)
          (exp_pos _).le
    _ = exp (384*n + 1 + -Y/16) := exp_three _ _ _
    _ ≤ exp (-(32*X)) := exp_le_exp.mpr (by linarith only [h])

/-- The condition between the inverse theorem at `c = b^49` and
`r = exp (-(2 b^1920))`. -/
lemma bill_rho {n : ℕ} (hb : (10:ℝ)^600 ≤ b) (hn : (n:ℝ) ≤ b) :
    ((4:ℝ)^n)^128 * (2 * exp (-((b^49)^40)/16)) ≤ (exp (-(2*b^1920)))^16 := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have ha : 385 * b^1 ≤ b^2 := step_pow hb1 (le_trans (by norm_num) h4) (by norm_num)
  have hb2 : b^2 ≤ b^1920 := pow_le_pow_right₀ hb1 (by norm_num)
  have hc : 528 * b^1920 ≤ b^1921 := step_pow hb1 (le_trans (by norm_num) h4) (by norm_num)
  have hd : b^1921 ≤ (b^49)^40 :=
    (pow_le_pow_right₀ hb1 (by norm_num : 1921 ≤ 49*40)).trans_eq (pow_mul b 49 40)
  exact rho_core (by linarith only [ha,hb2,hc,hd,hn,hb1])

lemma kappa_core {tot : ℕ} {X Y Z S : ℝ} (hZ : Z - 2*Y ≤ -X)
    (h : 12*(tot:ℝ) + 1 + 8*S ≤ X) :
    ((4:ℝ)^tot)^4 * (exp (-X) + exp Z * exp (-(2*Y))) ≤ (((exp (-S))^2)^2)^2 := by
  have h1 : ((4:ℝ)^tot)^4 ≤ exp (12*tot) := by
    calc ((4:ℝ)^tot)^4 ≤ (exp (3*tot))^4 :=
          pow_le_pow_left₀ (by positivity) (four_pow_le tot) 4
      _ = exp (12*tot) := by
          rw [← exp_nat_mul]
          congr 1
          push_cast
          ring
  have h2 : exp Z * exp (-(2*Y)) ≤ exp (-X) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [hZ])
  have h3 : (((exp (-S))^2)^2)^2 = exp (-(8*S)) := by
    rw [← pow_mul,← pow_mul,← exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [h3]
  have h21 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have h4 := mul_le_mul_of_nonneg_right h21 (exp_pos (-X)).le
  calc ((4:ℝ)^tot)^4 * (exp (-X) + exp Z * exp (-(2*Y)))
      ≤ exp (12*tot) * (exp 1 * exp (-X)) :=
        mul_le_mul h1 (by linarith only [h2,h4]) (by positivity) (exp_pos _).le
    _ = exp (12*tot + 1 + -X) := exp_three _ _ _
    _ ≤ exp (-(8*S)) := exp_le_exp.mpr (by linarith only [h])

/-- The condition of the comparison at budget `b^32` with
`ε₀ = exp (-(430 b^31))`. -/
lemma bill_kappa {tot : ℕ} (hb : (10:ℝ)^600 ≤ b) (ht : (tot:ℝ) ≤ b) :
    ((4:ℝ)^tot)^4 * (exp (-(b^32)) + exp ((b^32)^60) * exp (-(2*b^1920))) ≤
      (((exp (-(430*b^31)))^2)^2)^2 := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have hz : (b^32)^60 ≤ b^1920 :=
    (pow_mul b 32 60).symm.trans_le (pow_le_pow_right₀ hb1 (by norm_num))
  have h32 : b^32 ≤ b^1920 := pow_le_pow_right₀ hb1 (by norm_num)
  have ha : 3454 * b^31 ≤ b^32 := step_pow hb1 (le_trans (by norm_num) h4) (by norm_num)
  have hb31 : b ≤ b^31 := le_self_pow₀ hb1 (by norm_num)
  exact kappa_core (by linarith only [hz,h32]) (by linarith only [ha,hb31,ht,hb1])

/-- The bill of `mix_uniform` at the chosen sizes. -/
lemma bill_main {tot : ℕ} (hb : (10:ℝ)^600 ≤ b) (ht : (tot:ℝ) ≤ b) :
    exp (b^24) * (exp (14*b*(2*b^29)) * Real.sqrt (4 * exp (14*b*(60*b^30)) + 2) *
        exp (-(430*b^31)) +
      (exp (14*b*(2*b^29)) * Real.sqrt ((2:ℝ)^tot * (4 * exp (-(60*b^30)))) +
        exp (-(2*b^29)))) ≤ exp (-(b^29)) := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have hb0 : (0:ℝ) ≤ b := le_trans (by norm_num) hb1
  have h100 : (100:ℝ) ≤ b := le_trans (by norm_num) h4
  have eW : 14*b*(2*b^29) = 28*b^30 := by ring
  have eL : 14*b*(60*b^30) = 840*b^31 := by ring
  rw [eW,eL]
  have f1 : b^24 ≤ b^29 := pow_le_pow_right₀ hb1 (by norm_num)
  have f2 : 100 * b^29 ≤ b^30 := step_pow hb1 h100 (by norm_num)
  have f3 : 100 * b^30 ≤ b^31 := step_pow hb1 h100 (by norm_num)
  have f4 : b ≤ b^24 := le_self_pow₀ hb1 (by norm_num)
  have f5 : 100 * b^24 ≤ b^29 := step_pow hb1 h100 (by norm_num)
  have hs1 : Real.sqrt (4 * exp (840*b^31) + 2) ≤ exp (420*b^31 + 3) := by
    have hy : 4 * exp (840*b^31) + 2 ≤ (exp (420*b^31 + 3))^2 := by
      have e : (exp (420*b^31 + 3))^2 = exp (840*b^31) * exp 6 := by
        rw [← exp_nat_mul,← exp_add]
        congr 1
        push_cast
        ring
      have h6 : (6:ℝ) ≤ exp 6 := by linarith only [add_one_le_exp (6:ℝ)]
      have h1' : (1:ℝ) ≤ exp (840*b^31) := one_le_exp (by positivity)
      have h2' := mul_le_mul_of_nonneg_left h6 (exp_pos (840*b^31)).le
      rw [e]
      linarith only [h1',h2']
    calc Real.sqrt (4 * exp (840*b^31) + 2) ≤ Real.sqrt ((exp (420*b^31 + 3))^2) :=
          Real.sqrt_le_sqrt hy
      _ = exp (420*b^31 + 3) := Real.sqrt_sq (exp_pos _).le
  have hs2 : Real.sqrt ((2:ℝ)^tot * (4 * exp (-(60*b^30)))) ≤ exp (b + 2 - 30*b^30) := by
    have hy : (2:ℝ)^tot * (4 * exp (-(60*b^30))) ≤ (exp (b + 2 - 30*b^30))^2 := by
      have e : (exp (b + 2 - 30*b^30))^2 = exp (2*b + 4 - 60*b^30) := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [e]
      have h4' : (4:ℝ) ≤ exp 4 := by linarith only [add_one_le_exp (4:ℝ)]
      have h2t : (2:ℝ)^tot ≤ exp b := (two_pow_le tot).trans (exp_le_exp.mpr ht)
      calc (2:ℝ)^tot * (4 * exp (-(60*b^30))) ≤ exp b * (exp 4 * exp (-(60*b^30))) :=
            mul_le_mul h2t (mul_le_mul_of_nonneg_right h4' (exp_pos _).le) (by positivity)
              (exp_pos _).le
        _ = exp (b + 4 + -(60*b^30)) := exp_three _ _ _
        _ ≤ exp (2*b + 4 - 60*b^30) := exp_le_exp.mpr (by linarith only [hb0])
    calc Real.sqrt ((2:ℝ)^tot * (4 * exp (-(60*b^30)))) ≤
          Real.sqrt ((exp (b + 2 - 30*b^30))^2) := Real.sqrt_le_sqrt hy
      _ = exp (b + 2 - 30*b^30) := Real.sqrt_sq (exp_pos _).le
  have m1 : exp (b^24) * (exp (28*b^30) * Real.sqrt (4 * exp (840*b^31) + 2) *
      exp (-(430*b^31))) ≤ exp (-(b^29) - 2) := by
    calc exp (b^24) * (exp (28*b^30) * Real.sqrt (4 * exp (840*b^31) + 2) *
          exp (-(430*b^31)))
        ≤ exp (b^24) * (exp (28*b^30) * exp (420*b^31 + 3) * exp (-(430*b^31))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hs1 (exp_pos _).le) (exp_pos _).le) (exp_pos _).le
      _ = exp (b^24 + 28*b^30 + (420*b^31 + 3) + -(430*b^31)) := exp_four _ _ _ _
      _ ≤ exp (-(b^29) - 2) := exp_le_exp.mpr (by linarith only [f1,f2,f3,f4,h100])
  have m2 : exp (b^24) * (exp (28*b^30) *
      Real.sqrt ((2:ℝ)^tot * (4 * exp (-(60*b^30))))) ≤ exp (-(b^29) - 2) := by
    calc exp (b^24) * (exp (28*b^30) * Real.sqrt ((2:ℝ)^tot * (4 * exp (-(60*b^30)))))
        ≤ exp (b^24) * (exp (28*b^30) * exp (b + 2 - 30*b^30)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs2 (exp_pos _).le)
            (exp_pos _).le
      _ = exp (b^24 + 28*b^30 + (b + 2 - 30*b^30)) := exp_three _ _ _
      _ ≤ exp (-(b^29) - 2) := exp_le_exp.mpr (by linarith only [f1,f2,f4,h100])
  have m3 : exp (b^24) * exp (-(2*b^29)) ≤ exp (-(b^29) - 2) := by
    rw [← exp_add]
    exact exp_le_exp.mpr (by linarith only [f4,f5,h100])
  have h3e : (3:ℝ) ≤ exp 2 := by linarith only [add_one_le_exp (2:ℝ)]
  have hfin : 3 * exp (-(b^29) - 2) ≤ exp (-(b^29)) := by
    have e : exp (-(b^29)) = exp (-(b^29) - 2) * exp 2 := by
      rw [← exp_add]
      congr 1
      ring
    have h5 := mul_le_mul_of_nonneg_left h3e (exp_pos (-(b^29) - 2)).le
    rw [e]
    linarith only [h5]
  rw [mul_add,mul_add]
  linarith only [m1,m2,m3,hfin]

/-- The Lipschitz condition of `test_mix` at `b' = b^6` and `B = 2 b^30`. -/
lemma bill_lip (hb : (10:ℝ)^600 ≤ b) :
    2 + 2 * exp (b^6) + 8 * (b * (b * (b * (exp ((b^6)^5) * exp b)))) ≤
      2 * exp (2*b^30) := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have hb0 : (0:ℝ) ≤ b := le_trans (by norm_num) hb1
  have h100 : (100:ℝ) ≤ b := le_trans (by norm_num) h4
  have e5 : (b^6)^5 = b^30 := (pow_mul b 6 5).symm
  rw [e5]
  have hbe : b ≤ exp b := by linarith only [add_one_le_exp b]
  have h8 : (8:ℝ) ≤ exp 8 := by linarith only [add_one_le_exp (8:ℝ)]
  have hz : 0 ≤ exp (b^30) * exp b := by positivity
  have s1 : b * (exp (b^30) * exp b) ≤ exp b * (exp (b^30) * exp b) :=
    mul_le_mul_of_nonneg_right hbe hz
  have s2 : b * (b * (exp (b^30) * exp b)) ≤ exp b * (exp b * (exp (b^30) * exp b)) :=
    mul_le_mul hbe s1 (by positivity) (exp_pos _).le
  have s3 : b * (b * (b * (exp (b^30) * exp b))) ≤
      exp b * (exp b * (exp b * (exp (b^30) * exp b))) :=
    mul_le_mul hbe s2 (by positivity) (exp_pos _).le
  have s4 : 8 * (b * (b * (b * (exp (b^30) * exp b)))) ≤
      exp 8 * (exp b * (exp b * (exp b * (exp (b^30) * exp b)))) :=
    mul_le_mul h8 s3 (by positivity) (exp_pos _).le
  have e3 : exp 8 * (exp b * (exp b * (exp b * (exp (b^30) * exp b)))) =
      exp (8 + 4*b + b^30) := by
    simp only [← exp_add]
    congr 1
    ring
  rw [e3] at s4
  have f630 : b^6 ≤ b^30 := pow_le_pow_right₀ hb1 (by norm_num)
  have g1 : b ≤ b^29 := le_self_pow₀ hb1 (by norm_num)
  have g2 : 100 * b^29 ≤ b^30 := step_pow hb1 h100 (by norm_num)
  have hX1 : (1:ℝ) ≤ exp (8 + 4*b + b^30) := one_le_exp (by positivity)
  have hX2 : exp (b^6) ≤ exp (8 + 4*b + b^30) :=
    exp_le_exp.mpr (by linarith only [f630,hb0])
  have h5 : (5:ℝ) ≤ exp 5 := by linarith only [add_one_le_exp (5:ℝ)]
  have hX3 : 5 * exp (8 + 4*b + b^30) ≤ exp (2*b^30) := by
    calc 5 * exp (8 + 4*b + b^30) ≤ exp 5 * exp (8 + 4*b + b^30) :=
          mul_le_mul_of_nonneg_right h5 (exp_pos _).le
      _ = exp (5 + (8 + 4*b + b^30)) := (exp_add _ _).symm
      _ ≤ exp (2*b^30) := exp_le_exp.mpr (by linarith only [g1,g2,h100])
  linarith only [s4,hX1,hX2,hX3,exp_pos (2*b^30)]

variable {m d k : ℕ} {F : Test d k}

/-- Every local test with data bound `b` lies in `MixTest` at the sizes of the
bill. -/
theorem bill_mix (hb : (10:ℝ)^600 ≤ b) (h : Data F b) (g : Orbit m d k) :
    MixTest m (exp (14*b*(2*b^29))) (4 * exp (14*b*(60*b^30)) + 2)
      (4 * exp (-(60*b^30))) (exp (-(2*b^29))) (fun z => ((g.test F z : ℝ) : ℂ)) := by
  have h4 : (10:ℝ)^4 ≤ b := huge_ge hb
  have hb1 : (1:ℝ) ≤ b := le_trans (by norm_num) h4
  have h100 : (100:ℝ) ≤ b := le_trans (by norm_num) h4
  have g1 : b ≤ b^29 := le_self_pow₀ hb1 (by norm_num)
  have g2 : 100 * b^29 ≤ b^30 := step_pow hb1 h100 (by norm_num)
  have e5 : (b^6)^5 = b^30 := (pow_mul b 6 5).symm
  exact test_mix (b' := b^6) (E₁ := 2*b^29) (B := 2*b^30) (E := 60*b^30) h100 h g
    (by linarith only [g1,h100]) (le_self_pow₀ hb1 (by norm_num))
    (by rw [e5]; linarith only [g1,g2,h100]) (by linarith only [g1,g2,h100])
    (by linarith only [g1,g2,h100]) (bill_lip hb) (by linarith only [g1,g2,h100])

end DX

end FourTerm
