module

public import FourTermBound.DVDNRange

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

variable {q : ℕ}

theorem noise_price (A : Chart p w U) (call : Call p C δ w t I f U)
    (hq : q ≤ T p) :
    (I.n:ℝ)*((A.total:ℝ)+1) * ((q:ℝ)/exp (P p^12)) ≤ 1/(2*(T p:ℝ)) := by
  have hl : (A.total:ℝ) ≤ B p := A.parameters.dim call
  have hP := call.high_P
  have ht : 0 < (T p:ℝ) := time_pos p
  have hv : (I.n:ℝ) ≤ exp (P p) := by
    linarith only [call.dimension,call.B_P,add_one_le_exp (P p)]
  have hu : (A.total:ℝ)+1 ≤ exp (P p) :=
    (add_le_add (hl.trans call.B_P) le_rfl).trans (add_one_le_exp _)
  have hw : 2*(T p:ℝ) ≤ exp (P p)*exp (P p) := by
    rw [time_eq]
    apply mul_le_mul_of_nonneg_right _ ht.le
    rw [← time_eq]
    linarith only [hP,add_one_le_exp (P p)]
  have hh : (q:ℝ) ≤ exp (P p) := (Nat.cast_le.mpr hq).trans_eq (time_eq p).symm
  rw [le_div_iff₀ (by positivity),← mul_div_assoc,div_mul_eq_mul_div,div_le_one (exp_pos _)]
  apply (mul_le_mul (mul_le_mul (mul_le_mul hv hu (by positivity) (exp_pos _).le) hh
    (by positivity) (by positivity)) hw (by positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  have hl' := power_step (by linarith only [hP] : 100 ≤ P p) (by decide : 1 < 12)
  rw [pow_one] at hl'
  linarith only [hl',hP]

end DN
end FourTerm
