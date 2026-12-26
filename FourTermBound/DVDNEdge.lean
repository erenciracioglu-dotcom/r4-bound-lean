module

public import FourTermBound.DVDNBarrier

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

def edge (p : ℕ) (j : Fin n) (u : ℝ) (x : Vec n) :=
  clip (9-exp (B p^10)*|x j-u|)

lemma edge_bound (p : ℕ) (j : Fin n) (u : ℝ) (x : Vec n) :
    0 ≤ edge p j u x ∧ edge p j u x ≤ 1 := clip_cap _

lemma edge_major {j : Fin n} {u : ℝ} {x : Vec n} (h : |x j-u| ≤ 8*tau (B p)) :
    edge p j u x = 1 := by
  apply clip_one
  rw [tau,exp_neg,← div_eq_mul_inv,le_div_iff₀' (exp_pos _)] at h
  linarith only [h]

lemma edge_minor (p : ℕ) (j : Fin n) (u : ℝ) (x : Vec n) :
    edge p j u x ≤ indicator (|x j-u| ≤ 9*tau (B p)) := by
  unfold indicator
  split
  · exact (edge_bound _ _ _ _).2
  next h =>
    replace h := lt_of_not_ge h
    rw [tau,exp_neg,← div_eq_mul_inv,div_lt_iff₀' (exp_pos _)] at h
    exact (clip_zero (by linarith only [h] :
      9-exp (B p^10)*|x j-u| ≤ 0)).le

lemma edge_lip (hp : 100 ≤ B p) (j : Fin n) (u : ℝ) : Lip (edge p j u) (measureLip p) := by
  intro x y r hr he
  apply (clip_lip _ _).trans
  rw [sub_sub_sub_cancel_left,← mul_sub,abs_mul,abs_of_pos (exp_pos _),
    abs_sub_comm |y j-u| |x j-u|]
  have h := abs_abs_sub_abs_le_abs_sub (x j-u) (y j-u)
  rw [sub_sub_sub_cancel_right] at h
  apply mul_le_mul _ (h.trans (he j)) (abs_nonneg _) (exp_pos _).le
  change exp (B p^10) ≤ exp (5*E p)
  rw [exp_le_exp]
  linarith only [dm_long hp,(E_size hp).2]

lemma edge_scale (call : Call p C δ w t I f U) (j : Fin I.n) :
    1 ≤ tau (B p)*I.H j := by
  rw [tau,exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul,
    ← le_log_iff_exp_le (by exact_mod_cast I.pos j)]
  exact (call.power_P (by decide : 10 ≤ 10^25)).trans
    ((le_self_pow₀ (by linarith only [call.high_P]) (by decide : (30:ℕ) ≠ 0)).trans
      (call.log_side j).le)

end DN
end FourTerm
