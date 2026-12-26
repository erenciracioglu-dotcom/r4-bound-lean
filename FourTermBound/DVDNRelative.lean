module

public import FourTermBound.DVDNRegionMass

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

def slack (p : ℕ) := exp (-(B p^2))

lemma slack_pos (p : ℕ) : 0 < slack p := exp_pos _

lemma slack_budget (call : Call p C δ w t I f U) : 100*slack p ≤ δ*t/8 := by
  have hb := call.forecast.large
  have h : 1 ≤ (p:ℝ) := by
    suffices 1 ≤ p by exact_mod_cast this
    by_contra! hh
    have he : p = 0 := by omega
    rw [he,B,Nat.cast_zero,zero_pow (by decide : (10^14:ℕ) ≠ 0)] at hb
    norm_num at hb
  have hs : (p:ℝ)^2 ≤ B p := by rw [B];exact pow_le_pow_right₀ h (by decide : 2 ≤ 10^14)
  apply le_trans _ call.forecast.density
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 100] : 100 ≤ exp 100)
    (slack_pos p).le).trans
  rw [slack,← exp_add,exp_le_exp]
  nlinarith only [hb,hs]

lemma relative_spatial (call : Call p C δ w t I f U) :
    2*(I.n:ℝ)*exp (-(E p^6)) ≤ slack p * share p w U := by
  have hb := call.forecast.large
  have hn := call.dimension.trans (by linarith only [add_one_le_exp (B p)] : B p ≤ exp (B p))
  apply le_trans _ (mul_le_mul_of_nonneg_left (share_lower call) (slack_pos p).le)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) hn (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans
  rw [slack,← exp_add,← exp_add,← exp_add,exp_le_exp]
  have ha := power_step (dm_long hb) (by decide : 1 < 6)
  rw [pow_one] at ha
  linarith only [hb,ha,dm_size hb,dm_power hb (by decide : 2 ≤ 10^25)]

lemma relative_fiber (call : Call p C δ w t I f U) :
    exp (-(P p^6)) ≤ slack p * share p w U := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (share_lower call) (slack_pos p).le)
  rw [slack,← exp_add,exp_le_exp]
  have hp : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  have ha := power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 1 < 6)
  rw [pow_one] at ha
  linarith only [hp,ha,call.high_P,call.power_P (by decide : 2 ≤ 10^25)]

end DN
end FourTerm
