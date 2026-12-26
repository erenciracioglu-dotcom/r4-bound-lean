module

public import FourTermBound.DVDNRoots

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

def overhead (p n : ℕ) := 18*(n:ℝ)*tau (B p)

lemma overhead_pos (p n : ℕ) : 0 ≤ overhead p n := by
  unfold overhead tau
  positivity

lemma overhead_small (call : Call p C δ w t I f U) :
    overhead p I.n ≤ exp (-(B p^2)) := by
  have hh := call.forecast.large
  have hn := call.dimension.trans (by linarith only [add_one_le_exp (B p)] : B p ≤ exp (B p))
  have h₁ : 18 ≤ exp 18 := by linarith only [add_one_le_exp 18]
  unfold overhead tau
  apply (mul_le_mul_of_nonneg_right (mul_le_mul h₁ hn (by positivity) (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hh,power_step hh (by decide : 2 < 10),
    le_self_pow₀ (by linarith only [hh] : 1 ≤ B p) (by decide : (2:ℕ) ≠ 0)]

lemma overhead_le (call : Call p C δ w t I f U) : overhead p I.n ≤ 1 :=
  (overhead_small call).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _)))

lemma Chart.root_cap (A : Chart p w U) (call : Call p C δ w t I f U) :
    (I.sites.card:ℝ) ≤ (1+overhead p I.n)*A.roots.card := by
  have hx : -2 ≤ -(9*tau (B p)) := by linarith only [tau_small A.big]
  have ht : 1-overhead p I.n/2 ≤ (1-9*tau (B p))^I.n := by
    rw [overhead,sub_eq_add_neg 1 (9*tau (B p))]
    apply le_trans _ (one_add_mul_le_pow hx I.n)
    exact le_of_eq (by ring)
  have h : 1 ≤ (1+overhead p I.n)*(1-overhead p I.n/2) := by
    nlinarith only [mul_nonneg (overhead_pos p I.n) (sub_nonneg.mpr (overhead_le call))]
  have hh : 0 ≤ 1+overhead p I.n := add_nonneg zero_le_one (overhead_pos _ _)
  have he := ((mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg I.sites.card)).trans
    (A.roots_lower call))
  apply le_trans _ (mul_le_mul_of_nonneg_left he hh)
  rw [← mul_assoc]
  exact le_mul_of_one_le_left (by positivity) h

end DN
end FourTerm
