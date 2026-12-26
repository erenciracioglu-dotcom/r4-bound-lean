module

public import FourTermBound.DVDNRegion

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

lemma buffer_range (call : Call p C δ w t I f U) :
    exp (-(budget p w^2)) ≤ buffer p w ∧ buffer p w ≤ 1/4 := by
  have hb := call.forecast.large
  have ht := budget_ge p w
  have hw : exp (-(budget p w)) ≤ w := by
    have hh := call.late.budget
    rw [one_div,Real.log_inv] at hh
    rw [← le_log_iff_exp_le call.width]
    linarith only [hh,hb]
  unfold buffer
  constructor
  · rw [le_div_iff₀ (by norm_num)]
    apply le_trans _ (mul_le_mul call.forecast.gapLo hw (exp_pos _).le
      ((exp_pos _).le.trans call.forecast.gapLo))
    apply (mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
      (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    nlinarith only [hb,ht]
  · linarith only [mul_le_mul call.forecast.gapHi call.narrow call.width.le (by norm_num)]

lemma share_lower (call : Call p C δ w t I f U) : exp (-E p) ≤ share p w U := by
  have hb := call.forecast.large.trans (budget_ge p w)
  have hu : 1 ≤ budget p w := by linarith only [hb]
  have h₁ : B p ≤ budget p w^2 := (budget_ge p w).trans (le_self_pow₀ hu (by decide))
  have h₂ : (budget p w^2)^11 ≤ E p := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hu (by decide)).trans call.late.dr
  have h₃ : I.Long ((budget p w^2)^12) := by
    intro i
    apply le_trans _ (call.long i)
    rw [K,← pow_mul,← pow_mul]
    apply le_trans _ (le_self_pow₀ (by linarith only [dm_long call.forecast.large] : 1 ≤ E p)
      (by decide : 5000*10 ≠ (0:ℕ)))
    exact (pow_le_pow_right₀ hu (by decide)).trans call.late.dr
  obtain ⟨x,hx,he⟩ := DK.at_inner call.score call.target.le
  have hh := DK.mass (C:=100) le_rfl (budget p w^2) I d U.centered x (buffer p w)
    (by norm_num;exact call.forecast.large.trans h₁) (call.dimension.trans h₁)
    (call.capacity.trans h₁) h₃ hx (buffer_range call).1 (buffer_range call).2
  exact (exp_monotone (neg_le_neg h₂)).trans (hh.trans (avg.mono fun y _ => return_region he y))

end DN
end FourTerm
