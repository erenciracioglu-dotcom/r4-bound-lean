module

public import FourTermBound.DVNormal
public import FourTermBound.DVLocalScales

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace Smoothing

def djBudget (x : ℝ) := x^300
def shiftWidth (x : ℝ) := exp (-(djBudget x ^ 151))
def shiftError (x : ℝ) := exp (-(djBudget x))
def allowance (x : ℝ) := exp (-(x^260))
def reserve (x : ℝ) := exp (-(x^100005))
def earlyLip (x : ℝ) := exp (x^100004)

variable {x : ℝ} {d g q : ℕ} {S : Vec d}

lemma budget150 (x : ℝ) : djBudget x ^ 150 = x^45000 := by
  rw [djBudget,← pow_mul]

lemma radius151 (x : ℝ) : shiftWidth x = exp (-(x^45300)) := by
  rw [shiftWidth,djBudget,← pow_mul]

lemma combined_residue (hx : 100 ≤ x) (hg : 0 < g) (hq : 0 < q)
    (hg' : log g ≤ x^250) (hq' : log q ≤ djBudget x ^ 150) :
    log (↑(g*q):ℝ) ≤ residueCost x := by
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)]
  rw [budget150] at hq'
  have h := power_step hx (by decide : 45000 < 46000)
  have h₀ := pow_le_pow_right₀ (show 1 ≤ x by linarith) (by decide : 250 ≤ 45000)
  unfold residueCost
  linarith only [hg',hq',h,h₀,pow_nonneg (by linarith : 0 ≤ x) 45000]

lemma cost_log (hx : 100 ≤ x) (hs : ∀ i, 0 < S i) (hd : (d:ℝ) ≤ x)
    (hq : 0 < q) (hq' : log q ≤ djBudget x ^ 150) :
    log (cost S (shiftWidth x) q) ≤ x^46000 := by
  have hp : 0 < shiftWidth x := exp_pos _
  have h₀ : 1 ≤ x := by linarith
  have hu := log_le_log (cost_pos hs hp hq) (cost_bound hs hp hq)
  rw [log_pow,log_div (by positivity) hp.ne',log_mul (by positivity) (by positivity),
    radius151,log_exp] at hu
  rw [budget150] at hq'
  have ht : log 4 + log q - -(x^45300) ≤ 3*x^45300 := by
    linarith only [log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num),hq',hx,
      pow_le_pow_right₀ h₀ (by decide : 45000 ≤ 45300),
      le_self_pow₀ h₀ (by decide : (45300:ℕ) ≠ 0)]
  rw [radius151]
  apply hu.trans
  apply (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg d)).trans
  apply (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 3*x^45300)).trans
  rw [mul_left_comm x, mul_comm x, ← pow_succ,show (45300:ℕ)+1=45301 from rfl]
  linarith only [power_step hx (by decide : 45301 < 46000),
    pow_nonneg (by linarith : 0 ≤ x) 45301]

lemma reserve_big (hx : 100 ≤ x) (hs : ∀ i, 0 < S i) (hd : (d:ℝ) ≤ x)
    (hq : 0 < q) (hq' : log q ≤ djBudget x ^ 150) :
    cost S (shiftWidth x) q * (2*localMargin x) ≤ reserve x := by
  have h₁ : 0 < cost S (shiftWidth x) q := cost_pos hs (exp_pos _) hq
  rw [localMargin,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),reserve,
    ← log_le_log_iff (by positivity) (exp_pos _),log_mul h₁.ne' (exp_pos _).ne',log_exp,log_exp]
  have h₂ : 1 ≤ x := by linarith
  linarith only [cost_log hx hs hd hq hq',power_step hx (by decide : 100005 < 100010),
    pow_le_pow_right₀ h₂ (by decide : 46000 ≤ 100005),one_le_pow₀ h₂ (n:=100005)]

lemma shift_le (hx : 100 ≤ x) : shiftError x ≤ allowance x :=
  exp_monotone (neg_le_neg (pow_le_pow_right₀ (by linarith only [hx]) (by decide : 260 ≤ 300)))

end Smoothing
end FourTerm
