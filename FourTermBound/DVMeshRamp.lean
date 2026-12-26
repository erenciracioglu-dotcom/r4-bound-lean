module

public import FourTermBound.DVMeshBudget

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

attribute [local irreducible] npowRec

def slack (b : ℝ) := exp (-(b^180))
def ramp (b s : ℝ) := max 0 (1 - exp (b^180) * max 0 (s-1))

lemma slack_pos (b) : 0 < slack b := exp_pos _
lemma slack_le (b) : slack b ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (Even.pow_nonneg
  (by decide : Even 180) b))

lemma ramp_cap (b s) : 0 ≤ ramp b s ∧ ramp b s ≤ 1 := by
  unfold ramp
  exact ⟨le_max_left _ _,max_le zero_le_one (sub_le_self _
    (mul_nonneg (exp_pos _).le (le_max_left _ _)))⟩

lemma ramp_full (b : ℝ) (hs : s ≤ 1) : ramp b s = 1 := by
  rw [ramp,max_eq_left (sub_nonpos.mpr hs),mul_zero,sub_zero,max_eq_right zero_le_one]

lemma ramp_support (h : ramp b s ≠ 0) : s ≤ 1+slack b := by
  by_contra! hs
  have he : slack b ≤ max 0 (s-1) :=
    le_trans (by linarith only [hs]) (le_max_right _ _)
  apply h
  apply max_eq_left
  apply sub_nonpos.mpr
  apply le_trans _ (mul_le_mul_of_nonneg_left he (exp_pos _).le)
  rw [slack,← exp_add,add_neg_cancel,exp_zero]

lemma ramp_step (b : ℝ) (hr : 0 ≤ r) (hh : t-s ≤ r) :
    ramp b s ≤ exp (b^180)*r+ramp b t := by
  have h0 := mul_nonneg (exp_pos (b^180)).le hr
  have ht : max 0 (t-1) ≤ r + max 0 (s-1) :=
    max_le (add_nonneg hr (le_max_left _ _))
      (by linarith only [hh,le_max_right (0:ℝ) (s-1)])
  apply max_le (add_nonneg h0 (ramp_cap _ _).1)
  have hu : 1-exp (b^180)*max 0 (t-1) ≤ ramp b t := le_max_right _ _
  linarith only [hu,mul_le_mul_of_nonneg_left ht (exp_pos (b^180)).le]

lemma ramp_lip (b : ℝ) (hr : 0 ≤ r) (hh : |s-t| ≤ r) :
    |ramp b s-ramp b t| ≤ exp (b^180)*r := by
  rw [abs_sub_le_iff] at hh ⊢
  exact ⟨sub_le_iff_le_add.mpr (ramp_step b hr hh.2),
    sub_le_iff_le_add.mpr (ramp_step b hr hh.1)⟩

end DG.Mesh
end FourTerm
