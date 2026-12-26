module

public import FourTermBound.DVMenuCost
public import FourTermBound.DVLeftBound
public import FourTermBound.DVCubeAvg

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


open DQ
variable {q k : ℕ}


namespace Budget
variable (h : Budget x H b)
include h

lemma one_add_exp (h₁ : H ≤ y) : 1 + exp y ≤ exp (y + H) := by
  rw [exp_add]
  have ht : 1 ≤ exp y := one_le_exp (by linarith only [h.large,h₁])
  linarith only [ht,mul_le_mul_of_nonneg_left
    (show 2 ≤ exp H by linarith only [h.large,add_one_le_exp H]) (exp_pos y).le]

lemma sensitivity : FourTerm.leftPrice x (exp H) ≤ exp (6*H) := by
  have ht := exp_monotone h.dominates
  have hm : x^2 ≤ exp H :=
    ((pow_le_pow_right₀ (show 1 ≤ x by linarith only [h.big]) (by decide : 2 ≤ 5)).trans
      h.high).trans (by linarith only [add_one_le_exp H])
  have he : x^2 * exp x * (1+exp H) ≤ exp (4*H) := by
    refine (mul_le_mul (mul_le_mul hm ht (exp_pos _).le (exp_pos _).le)
      (h.one_add_exp le_rfl) (by positivity) (by positivity)).trans ?_
    rw [← exp_add,← exp_add]
    exact le_of_eq (congrArg exp (by ring))
  unfold FourTerm.leftPrice
  apply (mul_le_mul ht ((add_le_add_right he 1).trans
    (h.one_add_exp (by linarith only [h.large]))) (by positivity) (by positivity)).trans
  rw [← exp_add]
  exact le_of_eq (congrArg exp (by ring))

lemma tolerance :
    FourTerm.leftPrice x (exp H)*(2*exp (-(20*H))) ≤ DI.threshold x/16 := by
  apply (mul_le_mul_of_nonneg_right h.sensitivity (by positivity)).trans
  have ht : 32 ≤ exp H := by linarith only [add_one_le_exp H,h.large]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 16),DI.threshold]
  calc
    _ = 32 * (exp (6*H) * exp (-(20*H))) := by ring
    _ ≤ exp H * (exp (6*H) * exp (-(20*H))) := by gcongr
    _ ≤ _ := by
      rw [← exp_add,← exp_add,exp_le_exp]
      linarith only [h.high,h.large]

lemma motion : exp H * (2 / (pieces H:ℝ)) ≤ exp (-(20*H)) := by
  have hp : 0 < (pieces H:ℝ) := by exact_mod_cast
    (show 0 < pieces H from lt_of_lt_of_le (by decide) h.many)
  rw [← mul_div_assoc,div_le_iff₀ hp]
  apply le_trans _ (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (exp_pos _).le)
  apply (mul_le_mul_of_nonneg_left (show 2 ≤ exp H by
    linarith only [h.large,add_one_le_exp H]) (exp_pos H).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [h.large]
end Budget

end Menu
end DN
end FourTerm
