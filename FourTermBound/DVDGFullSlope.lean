module

public import FourTermBound.DVDHChoose
public import FourTermBound.DVDGWindowLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}


variable {z w y : Pair} {s : Finset Pair}

variable {U : Fin I.n → ℕ} {i : Fin I.n} {x x' : Pt I.n}



namespace Axes
variable (A B C : Axes J.n) {F : Padded I → ℂ}
attribute [local irreducible] npowRec

lemma dense_window (hr : Ranges I J N U b) (h : b ≤ R) :
    (N:ℝ)^2 ≤ exp (R/4)*(A.window (DH.whole J)).card := by
  have hh (j : Fin J.n) : (N:ℝ) ≤ 2*J.H j := by exact_mod_cast hr.half j
  rw [sq,A.window_size,Nat.cast_mul]
  change _ ≤ exp (R/4)*((J.H A.i:ℝ)*J.H A.j)
  apply (mul_le_mul (hh A.i) (hh A.j) (by positivity) (by positivity)).trans
  rw [mul_mul_mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith only [hr.large,h,add_one_le_exp (R/4)])
    (by positivity)

theorem spread3 (hr : Ranges I J N U b) (hn : 1 ≤ n) (hm : n ≤ 200000) :
    Spread (A.window (DH.whole J)) (columns U) (shift I (DH.whole J).step)
      (exp (-(b^n/2))) (exp (10*b*b^n)) := by
  have hp : 1 ≤ b := by linarith only [hr.large]
  have he := le_self_pow₀ hp (by omega : n ≠ 0)
  exact spread hr (DH.whole J).positive he ((pow_le_pow_right₀ hp hm).trans hr.length)
    (A.window_pos _) (A.dense_window hr he) (A.safe_window hr (DH.whole_slice hr.large J))

end Axes

end DG
end FourTerm
