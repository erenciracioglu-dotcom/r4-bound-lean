module

public import FourTermBound.DVMenuCost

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

namespace Menu
variable {x r H y : ℝ} {M : ℕ}



def steps (H : ℝ) : ℕ := ⌈exp (30*H)⌉₊

namespace Budget
variable (h : Budget x H b)
include h

lemma extends_far : 1 ≤ (steps H:ℝ) :=
  (one_le_exp (show 0 ≤ 30*H by linarith only [h.large])).trans (Nat.le_ceil _)

lemma extends_little : 4*(steps H:ℝ)*(2/(pieces H:ℝ)) ≤ exp (-x) := by
  have hp : 0 < (pieces H:ℝ) := by exact_mod_cast
    (show 0 < pieces H from lt_of_lt_of_le (by decide) h.many)
  have hl : (steps H:ℝ) ≤ exp (30*H+1) := by
    have he := (ceil_log (show 1 ≤ 30*H by linarith only [h.large])).2
    exact (log_le_iff_le_exp (zero_lt_one.trans_le h.extends_far)).mp he
  rw [← mul_div_assoc,div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
  rw [mul_right_comm,← exp_add]
  apply (mul_le_mul (show 4*2 ≤ exp H by linarith only [h.large,add_one_le_exp H])
    hl (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h.dominates,h.large]

lemma final_motion {z : ℝ} (hz : (steps H:ℝ)*z ≤ 10*exp H) :
    z ≤ exp (-(20*H)) := by
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le h.extends_far)
  apply hz.trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_right (show 10 ≤ exp H by
    linarith only [h.large,add_one_le_exp H]) (exp_pos H).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.large]

lemma scaled_motion {z : ℝ} (hh : z ≤ 2*r/(pieces H:ℝ)) (hr : 0 ≤ r) :
    4*(steps H:ℝ)*z ≤ r*exp (-x) := by
  rw [mul_div_right_comm] at hh
  linarith only [mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 4*(steps H:ℝ)),
    mul_le_mul_of_nonneg_right h.extends_little hr]
end Budget

end Menu
end DN
end FourTerm
