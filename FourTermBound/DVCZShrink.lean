module

public import FourTermBound.DVCZWindow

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

lemma down : r/H^3 ≤ w/H := by
  have hh := Wn.span.ho
  have h₁ : 1 ≤ H^3 := one_le_pow₀ (by linarith only [hh])
  exact (div_le_self Wn.reg.pos.le h₁).trans (by linarith only [Wn.reg.pos,Wn.small])

lemma inside : w/H ≤ R/H := by
  have hm := div_le_self Wn.parent.pos.le (show 1 ≤ H by linarith only [Wn.span.ho])
  exact div_le_div_of_nonneg_right (Wn.mid.trans hm) Wn.span.hp.le

lemma radius : Paid R r (42*log a) :=
  (Wn.cost.trans Wn.extra).relax Wn.reg.pos.le (by linarith only)

lemma drop : Paid r (r/H^3) (60*log a) := by
  have hp := Wn.span.hp
  unfold Paid
  rw [show (60:ℝ)=(60:ℕ) by norm_num,exp_nat_mul,exp_log Wn.span.ap,
    show a^60 = H^3 by rw [Wn.span.high,← pow_mul]]
  exact (mul_div_cancel₀ _ (pow_ne_zero 3 hp.ne')).symm.le

lemma log_m : log m ≤ log a := log_le_log Wn.span.mp Wn.span.size_m

lemma floor (hv : Paid r v (20000*log a+log m)) :
    Paid r (min v (r/H^3)) (20001*log a) := by
  have hh := Wn.span.scale.log_nn
  rcases le_total v (r/H^3) with he|he
  · rw [min_eq_left he]
    exact hv.relax (hv.pos Wn.reg.pos).le (by linarith only [Wn.log_m])
  rw [min_eq_right he]
  exact Wn.drop.relax (div_nonneg Wn.reg.pos.le (pow_nonneg Wn.span.hp.le _))
    (by linarith only [hh])

lemma descendant (Λ : Finset (CharG G)) (hv : Paid r v (20000*log a+log m)) :
    ∃ u, u ≤ v ∧ u ≤ r/H^3 ∧ Cell (Γ ∪ Λ) u L H ρ ∧ Paid R u (30000*log a) := by
  have hg := Wn.floor hv
  have hs : min v (r/H^3) ≤ 1 := (min_le_right _ _).trans
    ((div_le_self Wn.reg.pos.le (one_le_pow₀
      (show 1 ≤ H by linarith only [Wn.span.ho]))).trans Wn.reg.cap)
  obtain ⟨u,hu,hu',hf⟩ := Wn.span.choose_cell (Γ ∪ Λ) (hg.pos Wn.reg.pos) hs
  have hh : Paid (min v (r/H^3)) u (log a) := by
    rw [Paid,exp_log Wn.span.ap]
    linarith only [hu,mul_le_mul_of_nonneg_right Wn.span.scale.big hf.pos.le,hf.pos]
  exact ⟨u,hu'.trans (min_le_left _ _),hu'.trans (min_le_right _ _),hf,
    ((Wn.radius.trans hg).trans hh).relax hf.pos.le
      (by linarith only [Wn.span.scale.log_nn])⟩

lemma self_paid : Paid r r (20000*log a+log m) :=
  (Paid.refl r).relax Wn.reg.pos.le
    (add_nonneg (mul_nonneg (by norm_num) Wn.span.scale.log_nn) (log_nonneg Wn.span.mo))
end Window

end CZ
end FourTerm
