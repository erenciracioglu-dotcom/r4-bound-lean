module

public import FourTermBound.DVCZReach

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

lemma volume_power (hr : Reach a L R) :
    ((11/(r-r/H))^2)^Γ.card ≤ exp (toll L a) := by
  have hh := Wn.span.core_pos Wn.reg.pos
  have hl := Wn.span.scale.lp
  rw [← log_le_log_iff (by positivity) (exp_pos _),log_pow,log_pow,log_exp]
  change size Γ * ((2:ℕ) * log (11/(r-r/H))) ≤ _
  push_cast
  have ht : 0 ≤ 32000*L*log a :=
    mul_nonneg (by positivity) Wn.span.scale.log_nn
  have he := mul_le_mul_of_nonneg_left (Wn.log_scale hr) (size_nonneg Γ)
  unfold toll
  linarith only [he,mul_le_mul_of_nonneg_right Wn.rank ht,
    mul_nonneg (pow_nonneg hl.le 4) Wn.span.scale.log_nn]

lemma volume_ratio (hr : Reach a L R) :
    size (univ : Finset G) / volume Γ (H^2/r) (r-r/H) ≤ exp (toll L a) := by
  have hh := Wn.span.core_pos Wn.reg.pos
  have hc : r-r/H ≤ 1 := (sub_le_self r
    (div_nonneg Wn.reg.pos.le Wn.span.hp.le)).trans Wn.reg.cap
  rw [div_le_iff₀ (volume_pos _ _ _)]
  exact (ball_volume Γ hh hc).trans (mul_le_mul (Wn.volume_power hr)
    (volume_core Γ _ hh.le) (size_nonneg _) (exp_pos _).le)

lemma near (hr : Reach a L R) (hu : u ≤ L) :
    (noise Γ H r).Near (ball Γ r) (exp (-100*u)) := by
  intro g hg hg'
  apply (Wn.span.ratio_near Wn.rank Wn.reg g hg hg').trans
  apply add_le_add le_rfl
  rw [mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (Wn.volume_ratio hr) (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only [Wn.span.toll_half,Wn.span.toll_large,
    Wn.span.scale.lp,hu])

lemma exp_error (hr : Reach a L R) (hp : 4*toll L a ≤ p) (hu : u ≤ L) :
    4*exp (-p)*size (univ : Finset G)/volume Γ (H^2/r) (r-r/H) ≤ exp (-u) := by
  rw [mul_div_assoc]
  apply le_trans (mul_le_mul_of_nonneg_left (Wn.volume_ratio hr) (by positivity))
  rw [mul_assoc,← exp_add]
  apply le_trans (mul_le_mul_of_nonneg_right (show 4 ≤ exp 4 by
    linarith only [add_one_le_exp 4]) (exp_pos _).le)
  rw [← exp_add]
  exact exp_monotone (by linarith only [hp,Wn.span.toll_large,Wn.span.scale.large,hu])

lemma against (hr : Reach a L R) (hp : 4*toll L a ≤ p) (hu : u ≤ L)
    (ht : 0 < t) (hh : 2/t ≤ u)
    (hf : DC.Compared p b (4*exp (-p)) f) (hb : b ≤ 1+t/2) (z : G) :
    (noise Γ H r).pair.mean (fun x => f (z+x)) ≤ 1+t := by
  apply (sample_pair (div_nonneg (sq_nonneg H) Wn.reg.pos.le) (r-r/H)
    (Wn.price hr hp) hf z).trans
  have he := exp_low (show 0 < t/2 by positivity)
    (show 1/(t/2) ≤ u by rw [div_div_eq_mul_div,one_mul]; exact hh)
  linarith only [he,hb,Wn.exp_error hr hp hu]
end Window

end CZ
end FourTerm
