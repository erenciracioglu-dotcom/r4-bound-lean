module

public import FourTermBound.DVDNPolarScale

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

def tol (p : ℕ) := exp (-(P p^12))

lemma tol_half (call : Call p C δ w t I f U) : tol p ≤ 1/2 := by
  have h₁ := le_self_pow₀ (by linarith only [call.high_P] : 1 ≤ P p)
    (by decide : (12:ℕ) ≠ 0)
  rw [tol,exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [call.high_P,h₁,add_one_le_exp (P p^12)])

lemma tol_cost (call : Call p C δ w t I f U) : 4 * tol p ≤ exp (-(P p^7)) := by
  rw [tol]
  apply (mul_le_mul_of_nonneg_right
    (show 4 ≤ exp 4 by linarith only [add_one_le_exp 4]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 7 < 12),
    one_le_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (n:=7)]

lemma tilt_cost (call : Call p C δ w t I f U) : 2 * exp (P p^6) ≤ exp (P p^7) := by
  apply (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step (by linarith only [call.high_P] : 100 ≤ P p) (by decide : 6 < 7),
    one_le_pow₀ (by linarith only [call.high_P] : 1 ≤ P p) (n:=6)]

lemma safe_mass {M : ℝ} (call : Call p C δ w t I f U) (h : |M-1| ≤ tol p) : 1/2 ≤ M := by
  linarith only [(abs_le.mp h).1,tol_half call]

lemma tilt_error {M x y : ℝ} (call : Call p C δ w t I f U) (h : |M-1| ≤ tol p)
    (he : |x-y| ≤ tol p) (hy : |y| ≤ 1) : |x/M-y| ≤ exp (-(P p^7)) := by
  have hM := safe_mass call h
  have hp : 0 < M := by linarith only [hM]
  have ht : |x-y*M| ≤ tol p + tol p := by
    rw [show x-y*M = x-y-y*(M-1) by ring]
    apply (abs_sub _ _).trans
    rw [abs_mul]
    exact add_le_add he ((mul_le_of_le_one_left (abs_nonneg _) hy).trans h)
  apply le_trans _ (tol_cost call)
  rw [show x/M-y = (x-y*M)/M by field_simp,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  have hx : 0 ≤ tol p := (exp_pos _).le
  linarith only [ht,mul_le_mul_of_nonneg_left hM hx]

end DN
end FourTerm
