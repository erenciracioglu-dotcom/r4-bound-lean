module

public import FourTermBound.DVCZToll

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

namespace Window
variable (Wn : Window Γ a L H ρ R w r m)
include Wn

lemma attained (hr : Reach a L R) : Paid 1 r (31000*L*log a) :=
  (Paid.trans hr Wn.radius).relax Wn.reg.pos.le
    (by linarith only [Wn.span.log_le,Wn.span.scale.log_nn])

lemma log_inverse (hr : Reach a L R) : -log r ≤ 31000*L*log a := by
  have hh := log_le_log zero_lt_one (Wn.attained hr).le_exp
  rw [log_one,log_mul (exp_pos _).ne' Wn.reg.pos.ne',log_exp] at hh
  linarith only [hh]

lemma steep : 1 ≤ H^2/r := by
  rw [one_le_div Wn.reg.pos]
  exact Wn.reg.cap.trans (one_le_pow₀ (by linarith only [Wn.span.ho]))

lemma log_weight (hr : Reach a L R) :
    log (H^2/r) ≤ 32000*L*log a := by
  rw [log_div (pow_ne_zero 2 Wn.span.hp.ne') Wn.reg.pos.ne',log_pow,Wn.span.high,log_pow]
  push_cast
  linarith only [Wn.log_inverse hr,Wn.span.log_le,Wn.span.log_one]

lemma log_scale (hr : Reach a L R) : log (11/(r-r/H)) ≤ 32000*L*log a := by
  have hp := Wn.reg.pos
  have hh : r/H ≤ r/2 := div_le_div_of_nonneg_left hp.le (by norm_num)
    (by linarith only [Wn.span.ho])
  have hg : 11/(r-r/H) ≤ 22/r := by
    rw [div_le_div_iff₀ (Wn.span.core_pos hp) hp]
    linarith only [hh]
  apply (log_le_log (div_pos (by norm_num) (Wn.span.core_pos hp)) hg).trans
  rw [log_div (by norm_num) hp.ne']
  linarith only [Wn.log_inverse hr,Wn.span.log_one,
    log_le_sub_one_of_pos (show (0:ℝ) < 22 by norm_num)]

lemma price (hr : Reach a L R) (hp : 4*toll L a ≤ p) :
    size Γ * log (2+p+size Γ+8*(H^2/r)) ≤ p := by
  have hl := Wn.span.scale.lp
  have hp' : 2 ≤ p := by linarith only [hp,Wn.span.toll_large,Wn.span.scale.large]
  have hd : size Γ ≤ p := by
    linarith only [hp,Wn.span.toll_high,Wn.rank,size_nonneg Γ]
  have hs := Wn.steep
  have ht : 2+p+size Γ+8*(H^2/r) ≤ 12*p*(H^2/r) := by
    linarith only [hp',hd,hs,mul_le_mul_of_nonneg_right hp'
      (show 0 ≤ H^2/r by linarith only [hs]),
      le_mul_of_one_le_right (show 0 ≤ p by linarith only [hp']) hs]
  have hh : 1 ≤ 2+p+size Γ+8*(H^2/r) := by linarith only [hp',hs,size_nonneg Γ]
  apply le_trans (mul_le_mul_of_nonneg_right Wn.rank (log_nonneg hh))
  apply le_trans (mul_le_mul_of_nonneg_left (log_le_log
    (lt_of_lt_of_le zero_lt_one hh) ht) (pow_nonneg hl.le 3))
  have hp₀ : 0 < p := by linarith only [hp']
  rw [log_mul (by positivity) (by linarith only [hs]),log_mul (by norm_num) hp₀.ne']
  have hc : log 12 + log (H^2/r) ≤ 33000*L*log a := by
    linarith only [Wn.log_weight hr,Wn.span.log_one,
      log_le_sub_one_of_pos (show (0:ℝ) < 12 by norm_num)]
  have he := Wn.span.price_log hp
  unfold toll at hp
  linarith only [he,hp,hp₀,mul_le_mul_of_nonneg_left hc (pow_nonneg hl.le 3)]
end Window

end CZ
end FourTerm
