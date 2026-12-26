module

public import FourTermBound.DVCZDecision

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

def toll (L a : ℝ) := 10^6*L^4*log a
def Reach (a L R : ℝ) := Paid 1 R (30000*L*log a)

namespace Span
variable (hS : Span a L H ρ m)
include hS

lemma log_low : 1/2 ≤ log a :=
  log_two_low.trans (log_le_log (by norm_num) (by linarith only [hS.big]))

lemma log_one : 1 ≤ L*log a := by
  linarith only [mul_le_mul hS.scale.large hS.log_low (by norm_num) hS.scale.lp.le]

lemma log_le : log a ≤ L*log a :=
  le_mul_of_one_le_left hS.scale.log_nn (by linarith only [hS.scale.large])

lemma toll_pos : 0 < toll L a := by
  have hl := hS.scale.lp
  have hh : 0 < log a := by linarith only [hS.log_low]
  unfold toll
  positivity

lemma toll_high : 10^5 * L^3 ≤ toll L a := by
  unfold toll
  have he := mul_le_mul_of_nonneg_left hS.log_one (pow_nonneg hS.scale.lp.le 3)
  linarith only [he,pow_nonneg hS.scale.lp.le 3]

lemma toll_large : 10^5 * L ≤ toll L a :=
  le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀
    (by linarith only [hS.scale.large] : 1 ≤ L) (by decide : 3 ≠ 0)) (by norm_num)) hS.toll_high

lemma toll_half : 2*toll L a ≤ H := by
  have he := hS.order_bound 9 20 (by decide)
  rw [hS.high,toll,← hS.scale.sq,← pow_mul,show (2:ℕ)*4=8 by decide]
  have hh := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hS.ap)
    (pow_nonneg hS.ap.le 8)
  linarith only [he,hh,pow_nonneg hS.ap.le 8,pow_nonneg hS.ap.le 9]

lemma log_rank : log (4*L^3) ≤ 10*L*log a := by
  have hl := hS.scale.lp
  rw [log_mul (by norm_num) (by positivity),log_pow,show log L = 2*log a by rw [← hS.scale.sq,log_pow]; norm_num]
  push_cast
  linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4),hS.log_one,hS.log_le]

lemma price_log (hp : 4*toll L a ≤ p) :
    L^3 * log p ≤ p/2 := by
  have hl := hS.scale.lp
  have hp' : 0 < p := lt_of_lt_of_le (by have := hS.toll_pos; positivity) hp
  have hh := log_le_sub_one_of_pos (show 0 < p/(4*L^3) by positivity)
  rw [log_div hp'.ne' (by positivity)] at hh
  have he := mul_le_mul_of_nonneg_left hh (show 0 ≤ 4*L^3 by positivity)
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ (by positivity)] at he
  have hg := mul_le_mul_of_nonneg_left hS.log_rank (pow_nonneg hl.le 3)
  have ht := hS.toll_pos
  unfold toll at hp ht
  linarith only [hp,ht,he,hg,pow_nonneg hl.le 3]
end Span

end CZ
end FourTerm
