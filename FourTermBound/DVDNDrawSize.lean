module

public import FourTermBound.DVMarginal
public import FourTermBound.DVIntegerRange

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

lemma time_eq (p : ℕ) : exp (P p) = T p := by rw [P,exp_log (time_pos p)]

lemma raw_size (call : Call p C δ w t I f U) (i : Fin I.n) :
    exp (P p^12) ≤ (I.H i:ℝ)*exp (-(2000*P p)) := by
  have hh := call.high_P
  have he : 100 ≤ P p := by linarith only [hh]
  have hk : P p ^ 13 ≤ K p ^ 10 :=
    ((pow_le_pow_right₀ (by linarith only [hh]) (by decide : 13 ≤ 1000)).trans
      call.late.rank).trans (le_self_pow₀ (one_le_pow₀
        (by linarith only [hh] : 1 ≤ P p) |>.trans call.late.rank) (by decide))
  have hz := I.pos i
  rw [← le_log_iff_exp_le (by positivity),log_mul (by positivity) (exp_pos _).ne',log_exp]
  have ha : 10000 * P p ≤ P p^12 := by
    have ht := power_step he (by decide : 1 < 2)
    rw [pow_one] at ht
    linarith only [ht,power_step he (by decide : 2 < 12)]
  linarith only [ha,power_step he (by decide : 12 < 13),hh,hk,call.long i]

lemma width_min (call : Call p C δ w t I f U) {x : ℝ} (hx : 0 < x) (hl : x ≤ B p + 32) :
    exp (-(5*P p)) ≤ sigma p/(1000*x) := by
  have hz := call.high_P
  have he : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  have ht : 1000*x ≤ exp 1000*exp (B p+32) :=
    mul_le_mul (by linarith only [add_one_le_exp 1000])
      (by linarith only [hl,add_one_le_exp (B p+32)]) hx.le (exp_pos _).le
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
  rw [sigma,← exp_add,← exp_add,exp_le_exp]
  linarith only [hz,he,call.B_P]

lemma half_min (A : Chart p w U) (call : Call p C δ w t I f U) (h : Bool)
    (j : Option (Fin A.total)) : exp (-(5*P p)) ≤ A.half h j := by
  have hk := width_min call (x:=I.n+32) (by positivity) (add_le_add call.dimension le_rfl)
  cases j with
  | none =>
    have ht : exp (-(5*P p)) ≤ tau (B p) := by
      rw [tau,exp_le_exp]
      linarith only [call.high_P,call.power_P (by decide : 10 ≤ 10^25)]
    cases h
    · exact ht
    · change _ ≤ 1/2-4*tau (B p)
      linarith only [ht,tau_small A.big]
  | some j =>
    rw [Chart.half,Chart.noiseWidth]
    split
    · exact hk.trans (div_le_div_of_nonneg_right (sigma_tau A.big) (by positivity))
    have hm : (A.total:ℝ) ≤ B p := A.parameters.dim call
    have hn : 0 < (A.total:ℝ) := by exact_mod_cast A.total_pos
    exact (width_min call hn (by linarith only [hm])).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (by positivity) (by linarith only [hn]))

end DN
end FourTerm
