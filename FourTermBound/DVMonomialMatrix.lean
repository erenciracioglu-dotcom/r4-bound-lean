module

public import FourTermBound.DVMonomial

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM FiberSum FiberSum.Split
variable {n j k : ℕ} {X : Table n j} {e : Moving j × Bool → Fin n}


lemma product_swap (x y : Col j) : productCol x y = productCol y x := by
  funext u
  change gather _ u = gather _ u
  rcases u with (_|i)|p <;> simp only [gather,tensor] <;> ring

def quadratics (X : Table n j) : Matrix (Pos j) (Mono n) ℤ :=
  Matrix.of fun i m => square (rows X) (mono m.val.1 m.val.2) i

lemma quad_col (X : Table n j) (s t : Var n) :
    (quadratics X).col (mon s t) = square (rows X) (mono s t) := by
  change square (rows X) (mono (mon s t).val.1 (mon s t).val.2) = _
  rcases mon_cases s t with h|h <;> rw [h]
  rw [square,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,mono,mono,pull_tensor,pull_tensor]
  exact product_swap _ _

lemma mul_one_col {α β : Type} [Fintype β] [DecidableEq β] (M : Matrix α β ℤ) (i : β) :
    M.mulVec (unitAt i) = M.col i := by
  funext k
  simp [mulVec,dotProduct,unitAt,mul_ite]

lemma range_le_of_unit {α G : Type} [Fintype α] [DecidableEq α] [AddCommGroup G]
    (F : (α → ℤ) →+ G) (H : AddSubgroup G)
    (hu : ∀ i, F (unitAt i) ∈ H) : F.range ≤ H := by
  rintro _ ⟨x,rfl⟩
  have he : x = ∑ t, x t • unitAt t := by
    funext t
    simp [zsmul_eq_mul,unitAt,mul_ite]
  rw [he,map_sum]
  apply H.sum_mem
  intro i _
  rw [map_zsmul]
  exact H.zsmul_mem (hu i) _

lemma mono_unit (i k : Var n) : mono i k = unitAt (i,k) := by
  funext p
  simp [mono,tensor,unitAt,Prod.ext_iff]
  split_ifs <;> simp_all

theorem quad_range (X : Table n j) :
    (quadratics X).mulVecLin.toAddMonoidHom.range = (square (rows X)).range := by
  apply le_antisymm
  · apply range_le_of_unit
    intro i
    change (quadratics X).mulVec _ ∈ _
    rw [mul_one_col]
    exact AddMonoidHom.mem_range.mpr ⟨mono i.val.1 i.val.2,rfl⟩
  apply range_le_of_unit
  rintro ⟨s,t⟩
  refine AddMonoidHom.mem_range.mpr ⟨unitAt (mon s t),?_⟩
  change (quadratics X).mulVec _ = _
  rw [mul_one_col,quad_col,mono_unit]

theorem quad_left (X : Table n j) (he : Function.Injective e) :
    left (slot he) (quadratics X) = squareMatrix e X := by
  ext i u
  change (quadratics X).col (tag e u) i = (squareMatrix e X).col u i
  rcases pos_cases u with rfl|⟨s,rfl⟩
  · rw [tag_root,quad_col,constant_column]
  rw [tag_location,quad_col,product_column]

end Cubes.Count
end FourTerm
