module

public import FourTermBound.DVCubeVertex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
namespace Cube
open Grid
variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d} {R : κ → κ → Pt d}
  {Z : Space W κ} {v : Option ι → κ → ℤ}
variable [DecidableEq κ] [DecidableEq ι] {η : Option ι → κ → ℤ} {D : ℤ}

omit [DecidableEq κ] [DecidableEq ι] in
lemma dot_comm (a c : κ → ℤ) : dotInt a c = dotInt c a := by
  exact sum_congr rfl fun _ _ => mul_comm _ _

def coord (w : κ → ℤ) : (κ → ℤ) →+ ℤ where
  toFun a := dotInt a w
  map_zero' := by simp [dotInt]
  map_add' a c := by simp only [dotInt,Pi.add_apply,add_mul,sum_add_distrib]

omit [DecidableEq ι] in
lemma unit (s : κ) (w : κ → ℤ) : coord w (unitAt s) = w s := by
  change dotInt _ _ = _
  simp [dotInt,unitAt,ite_mul]

structure Dual (v η : Option ι → κ → ℤ) (D : ℤ) : Prop where
  nz : D ≠ 0
  dual : ∀ i j, coord (v j) (η i) = if i = j then D else 0

variable [Fintype ι]
def error (v η : Option ι → κ → ℤ) (D : ℤ) (s : κ) :=
  D • unitAt s - ∑ i, v i s • η i

lemma Dual.vanish (h : Dual v η D) (s : κ) (i : Option ι) :
    coord (v i) (error v η D s) = 0 := by
  simp only [error,map_sub,map_sum,map_zsmul,unit,h.dual]
  simp only [zsmul_eq_mul,Int.cast_id,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [mul_comm,sub_self]

omit [DecidableEq κ] [DecidableEq ι] [Fintype ι] in
lemma read_vertex (v : Option ι → κ → ℤ) (s : Finset ι) (a : κ → ℤ) :
    dotInt a (vertex v s) = coord (v none) a + ∑ i ∈ s, coord (v (some i)) a := by
  rw [dot_comm]
  change coord a _ = _
  simp only [vertex,map_add,map_sum]
  exact congrArg₂ (·+·) (dot_comm _ _) (sum_congr rfl fun _ _ => dot_comm _ _)

lemma Dual.error_vertex (h : Dual v η D) (s : κ) (t : Finset ι) :
    dotInt (error v η D s) (vertex v t) = 0 := by
  simp [read_vertex,h.vanish]

omit [DecidableEq κ] [Fintype ι] in
lemma Dual.bit (h : Dual v η D) (i : ι) (s : Finset ι) :
    dotInt (η (some i)) (vertex v s) = 0 ∨
    dotInt (η (some i) - η none) (vertex v s) = 0 := by
  by_cases hi : i ∈ s
  · right
    simp [read_vertex,h.dual,hi]
  left
  simp [read_vertex,h.dual,hi]

end Cube
end DM
end FourTerm
