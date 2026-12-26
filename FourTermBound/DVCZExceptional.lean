module

public import FourTermBound.DVCZBuild

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u w K p : ℝ}
variable {A C U P : Finset G} {m n : ℕ}

variable {x y : G}

variable {η R η' : ℝ} {f : G → ℝ}

variable {μ : Law G} {t c τ : ℝ}

variable {β D E : ℝ}

variable {F : G → ℝ} {V W B : Finset G}

variable {z s : G}

variable {β' q : ℝ} {Q : Finset G}

open ShiftRoth.Pair ShiftRoth.Pair.Optimize
local notation "av" => ShiftRoth.avg
variable {h d M : ℝ}

variable {ρ κ σ θ : ℝ}

variable {H R' : ℝ}

variable {k : ℕ} {δ : ℝ}

variable {b' v : ℝ} {J : Step G}

open ShiftRoth.Pair.Optimize.Levels

lemma log_two_low : 1/2 ≤ log 2 := by
  have hh := log_le_sub_one_of_pos (show (0:ℝ)<2⁻¹ by norm_num)
  rw [log_inv] at hh
  linarith only [hh]

lemma half_tail (hn : 200*u ≤ n) : (1/2:ℝ)^n ≤ exp (-100*u) := by
  have he : (1/2:ℝ) = exp (-(log 2)) := by
    rw [exp_neg,exp_log (by norm_num),one_div]
  rw [he,← exp_nat_mul]
  exact exp_monotone (by linarith only [hn,mul_le_mul_of_nonneg_left log_two_low (Nat.cast_nonneg (α:=ℝ) n)])

lemma exp_low (ht : 0 < t) (hu : 1/t ≤ u) : exp (-u) ≤ t := by
  rw [exp_neg,← one_div]
  exact (div_le_iff₀ (exp_pos _)).mpr
    (by linarith only [mul_le_mul_of_nonneg_left (hu.trans
      (show u ≤ exp u by linarith only [add_one_le_exp u])) ht.le,
      mul_div_cancel₀ (1:ℝ) ht.ne'])

lemma exceptional (hu : 10^5 ≤ u) (ht : 0 < t) (h : 1/t ≤ u)
    (hn : 200*u ≤ n) (hb : β ≤ 2) :
    (exp (30*u)*exp u+β)*(4*(1/2)^n+3*exp (-100*u)) ≤ t := by
  have hp : 0 ≤ u := by linarith only [hu]
  have he : exp (30*u)*exp u+β ≤ 3*exp (31*u) := by
    rw [← exp_add,show 30*u+u=31*u by ring]
    linarith only [one_le_exp (mul_nonneg (by norm_num : (0:ℝ) ≤ 31) hp),hb]
  have hh : 4*(1/2)^n+3*exp (-100*u) ≤ 7*exp (-100*u) := by
    linarith only [half_tail hn]
  apply le_trans (mul_le_mul he hh (by positivity) (by positivity))
  apply le_trans _ (exp_low ht h)
  rw [mul_mul_mul_comm,← exp_add]
  have hc : 3*7 ≤ exp (68*u) := by linarith only [add_one_le_exp (68*u),hu]
  apply le_trans (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only)

lemma missed_small (hu : 10^5 ≤ u) (hr : 0 < ρ) (h : 3/ρ ≤ u) :
    3*exp (-100*u) ≤ ρ := by
  have hh : 1/(ρ/3) ≤ 100*u := by rw [div_div_eq_mul_div,one_mul]; linarith only [hu,h]
  have he := exp_low (by positivity) hh
  rw [neg_mul]
  linarith only [he]

end CZ
end FourTerm
