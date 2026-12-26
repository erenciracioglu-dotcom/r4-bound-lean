module

public import FourTermBound.DVLatticeSystem

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
namespace Lattice
open Module
variable {d n : ℕ} {P : Endo d} {x : V d} {h : Pt d}

namespace Pivot
variable (A : Pivot P)

variable (F : System A.reduce n)


def tail (i : Fin n) := A.adjust (F.z i)
def lead : Form d := A.weight.comp (F.rest (A.tail F))

lemma tail_eq (i : Fin n) : A.reduce (point (A.tail F i)) = A.reduce (point (F.z i)) :=
  A.same _

lemma tail_pos (i : Fin n) : 0 < ‖P (point (A.tail F i))‖ := by
  apply norm_pos_iff.mpr
  intro he
  exact (norm_pos_iff.mp (F.pos i)) ((A.tail_eq F i).symm.trans (A.factor he))

lemma lead_one : A.lead F (point A.h) = 1 := by
  rw [lead,LinearMap.comp_apply,System.rest_def]
  have he (i) : F.L i (point A.h) = 0 := F.zero i A.killed
  simp only [he,zero_smul,sum_const_zero,sub_zero,A.weight_one]

lemma lead_zero (i : Fin n) : A.lead F (point (A.tail F i)) = 0 := by
  rw [lead,LinearMap.comp_apply,F.at_z _ (A.tail_eq F),map_zero]

lemma lead_int (z : Pt d) : ∃ a : ℤ, A.lead F (point z) = (a : ℝ) := by
  have hk := F.kill _ (A.tail_eq F) (point z)
  obtain ⟨y,hy⟩ := F.rest_integer (A.tail F) z
  rw [hy] at hk
  rw [lead,LinearMap.comp_apply,hy]
  exact A.integral y hk

lemma residual (x : V d) : A.lead F x • A.g =
    P x - ∑ i, F.L i x • P (point (A.tail F i)) := by
  have hk := F.kill _ (A.tail_eq F) x
  rw [reduce_def,sub_eq_zero] at hk
  rw [lead,LinearMap.comp_apply,← hk]
  simp only [System.rest_def,map_sub,map_sum,map_smul]

lemma tail_bound (i) (x : V d) :
    |F.L i x| * ‖P (point (A.tail F i))‖ ≤ (6 * cost d n) * ‖P x‖ := by
  have h₁ := A.small_rep _ (norm_pos_iff.mp (F.pos i))
  apply (mul_le_mul_of_nonneg_left h₁ (abs_nonneg (F.L i x))).trans
  have h₂ := mul_le_mul_of_nonneg_left (A.reduce_bound x)
    (zero_le_one.trans (cost_one d n))
  linarith only [F.bound i x,h₂]

lemma lead_bound (hd : n ≤ d) (x : V d) :
    |A.lead F x| * ‖P (point A.h)‖ ≤ cost d (n+1) * ‖P x‖ := by
  change _ * ‖A.g‖ ≤ _
  rw [← Real.norm_eq_abs,← norm_smul,A.residual]
  apply (norm_sub_le _ _).trans
  have hs : ‖∑ i, F.L i x • P (point (A.tail F i))‖ ≤
      ∑ _ : Fin n, 6 * cost d n * ‖P x‖ := by
    apply (norm_sum_le _ _).trans
    refine sum_le_sum fun i _ => ?_
    rw [norm_smul,Real.norm_eq_abs]
    exact A.tail_bound F i x
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hs
  apply (add_le_add le_rfl hs).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right (cost_step hd) (norm_nonneg _))
  exact le_of_eq (by ring)

end Pivot
end Lattice
end DL
end FourTerm
