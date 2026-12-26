module

public import FourTermBound.DVLatticeStep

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


def g := P (point A.h)
def weight : Form d where
  toFun x := P x A.j / A.g A.j
  map_add' x y := by rw [map_add,Pi.add_apply,add_div]
  map_smul' c x := by
    simp only [map_smul,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_div_assoc]

def reduce : Endo d := P - A.weight.smulRight A.g

lemma at_g : A.g A.j ≠ 0 := abs_pos.mp (A.full.symm ▸ A.pos : 0 < |A.g A.j|)

lemma weight_def (x) : A.weight x = P x A.j / A.g A.j := rfl
lemma weight_one : A.weight (point A.h) = 1 := div_self A.at_g
lemma reduce_def (x) : A.reduce x = P x - A.weight x • A.g := rfl

lemma killed : A.reduce (point A.h) = 0 := by
  rw [reduce_def,A.weight_one,one_smul,g,sub_self]

lemma factor {x : V d} (hx : P x = 0) : A.reduce x = 0 := by
  rw [reduce_def,A.weight_def,hx,Pi.zero_apply,zero_div,zero_smul,sub_zero]

lemma rank_drop : finrank ℝ ↥A.reduce.range < finrank ℝ ↥P.range := by
  have hk : P.ker < A.reduce.ker := by
    refine lt_of_le_not_ge (fun x hx => A.factor hx) (fun h => ?_)
    have he : P (point A.h) = 0 := h (LinearMap.mem_ker.mpr A.killed)
    exact (norm_pos_iff.mp A.pos) he
  have := Submodule.finrank_lt_finrank_of_lt hk
  have h₁ := A.reduce.finrank_range_add_finrank_ker
  have h₂ := P.finrank_range_add_finrank_ker
  omega

lemma weight_bound (x : V d) : |A.weight x| * ‖A.g‖ ≤ ‖P x‖ := by
  have he : |A.g A.j| = ‖A.g‖ := A.full
  rw [weight_def,abs_div,he,div_mul_cancel₀ _ (ne_of_gt (show 0 < ‖A.g‖ from A.pos))]
  exact abs_coord _ _

lemma reduce_bound (x : V d) : ‖A.reduce x‖ ≤ 2 * ‖P x‖ := by
  rw [reduce_def,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add le_rfl (A.weight_bound _)

def adjust (z : Pt d) : Pt d :=
  fun i => z i - round (A.weight (point z))*A.h i

lemma adjust_pt (z : Pt d) : point (A.adjust z) =
    point z - ((round (A.weight (point z)) : ℤ):ℝ) • point A.h := by
  funext i
  simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,point,adjust,Int.cast_sub,Int.cast_mul]

lemma same (z : Pt d) : A.reduce (point (A.adjust z)) = A.reduce (point z) := by
  rw [adjust_pt,map_sub,map_smul,A.killed,smul_zero,sub_zero]

lemma near (z : Pt d) : ‖P (point (A.adjust z))‖ ≤ ‖A.reduce (point z)‖ + ‖A.g‖/2 := by
  have he : P (point (A.adjust z)) = A.reduce (point z) +
      (A.weight (point z) - (round (A.weight (point z)):ℝ)) • A.g := by
    rw [adjust_pt,map_sub,map_smul,reduce_def,sub_smul,g]
    abel
  rw [he]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Real.norm_eq_abs]
  apply add_le_add le_rfl
  apply (mul_le_mul_of_nonneg_right (abs_sub_round _) (norm_nonneg _)).trans
  exact le_of_eq (by ring)

end Pivot
end Lattice
end DL
end FourTerm
