module

public import FourTermBound.DVDeckIndex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

def lift (x : β → ℤ) (i : β) : ℝ := x i
def real (B : Matrix α β ℤ) : Matrix α β ℝ := B.map fun n => (n:ℝ)
def mapOut (A : Matrix α α ℤ) (B : Matrix α β ℤ) (v : α → ℝ) (t : β → ℝ) :=
  (real A).mulVec v + (real B).mulVec t

def correction (A : Matrix α α ℤ) (B : Matrix α β ℤ) (u : β → ℝ) :=
  solve (real A) (real B) 0 u

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma lift_add (a b : β → ℤ) : lift (a+b) = lift a+lift b := by
  funext i; simp [lift]

omit [Fintype α] [DecidableEq α] in
lemma lift_mul (B : Matrix α β ℤ) (x : β → ℤ) : lift (B.mulVec x) = (real B).mulVec (lift x) := by
  funext i
  simp [real,lift,mulVec,dotProduct]

lemma invertible (hA : A.det ≠ 0) : IsUnit (real A).det := by
  rw [real,← Int.cast_det,isUnit_iff_ne_zero]
  exact_mod_cast hA

lemma solve_unique (hA : A.det ≠ 0) {y : α → ℝ} (he : mapOut A B v t = y) :
    solve (real A) (real B) y t = v := by
  rw [← he,mapOut,solve,add_sub_cancel_right,mulVec_mulVec,nonsing_inv_mul _ (invertible hA),
    one_mulVec]

lemma correct (hA : A.det ≠ 0) (B : Matrix α β ℤ) (u : β → ℝ) :
    mapOut A B (correction A B u) u = 0 := by
  rw [mapOut,correction,solve,mulVec_mulVec,mul_nonsing_inv _ (invertible hA),one_mulVec,
    sub_add_cancel]

omit [DecidableEq α] in
lemma mapOut_add (A : Matrix α α ℤ) (B : Matrix α β ℤ) (v v' : α → ℝ) (t t' : β → ℝ) :
    mapOut A B (v+v') (t+t') = mapOut A B v t + mapOut A B v' t' := by
  simp only [mapOut,mulVec_add]
  abel

lemma deck_solve (hA : A.det ≠ 0) (B : Matrix α β ℤ) (v : α → ℝ) (t u : β → ℝ)
    (r : β → ℤ) (w : α → ℤ) (x : β → ℤ) :
    solve (real A) (real B) (mapOut A B v t + lift (label A B w x).val)
      (t+u+lift (x+r)) = v + correction A B (u+lift r) + lift w := by
  apply solve_unique hA
  rw [show t+u+lift (x+r)=t+(u+lift r)+lift x by rw [lift_add]; abel,
    mapOut_add,mapOut_add,correct hA,add_zero]
  congr 1
  rw [mapOut,← lift_mul,← lift_mul,← lift_add]
  rfl

end Cover
end FiberSum
end FourTerm
