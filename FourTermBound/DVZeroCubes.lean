module

public import FourTermBound.DVDesignated

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n a L : ℕ} {I : Box} {b : ℝ}

lemma zero_full (X : Data n 0) : Full X := by
  exact linearIndependent_empty_type

lemma zero_index (X : Data n 0) : index X = 1 := by
  have he : (differences X).range = ⊤ := by
    apply top_unique
    intro x _
    exact ⟨0,Subsingleton.elim _ _⟩
  rw [index,he,AddSubgroup.index_top]

lemma pos_empty (r : Pos 0) : r = root 0 := by
  rcases r with (_|i)|p
  · rfl
  · exact Fin.elim0 i
  · exact Fin.elim0 p.val.1

lemma zero_scaled (e : Moving 0 × Bool → Fin n) (X : Table n 0) (L : ℕ) :
    scaled e X L = 1 := by
  ext r c
  rw [pos_empty r,pos_empty c,scaled_apply,square_root,Matrix.one_apply]
  simp [unitAt]

lemma zero_good (D : Layout I 0 a L) (hj : 0 ≤ 3) (b : ℝ) (X : Table I.n 0) :
    D.Good hj b X := by
  have he : exp (-(b^4)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨?_,zero_full _,?_,fun z => ?_⟩
  · simpa only [pow_zero,mul_one,Matrix.det_isEmpty,Int.cast_one,abs_one] using he
  · rw [zero_index,Nat.cast_one]
    exact one_le_exp (by positivity)
  · rw [zero_scaled,Matrix.det_one,abs_one]
    exact he

end Count
end Cubes
end FourTerm
