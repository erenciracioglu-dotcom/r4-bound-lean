module

public import FourTermBound.DVMonoFaces

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Count
open Matrix DM DM.Cube Grid
variable {d n j : ℕ} {W : Kernel d}

open FiberSum.Cover
variable {X : Table n j}

variable {α β ι κ : Type} [Fintype α] [Fintype β]

def readZ (c : α → ℤ) (z : α → ι → ℤ) := ∑ k, c k • z k
def readR (c : α → ℤ) (x : α → ι → ℝ) := ∑ k, (c k:ℝ) • x k

def sendZ (R : Matrix α β ℤ) (z : β → ι → ℤ) (i : α) := readZ (R i) z
def sendR (R : Matrix α β ℤ) (x : β → ι → ℝ) (i : α) := readR (R i) x

lemma readZ_at (c : α → ℤ) (z : α → ι → ℤ) (i : ι) :
    readZ c z i = ∑ k, c k * z k i := by
  simp only [readZ,Finset.sum_apply,Pi.smul_apply]
  simp

lemma readR_at (c : α → ℤ) (x : α → ι → ℝ) (i : ι) :
    readR c x i = ∑ k, (c k:ℝ) * x k i := by
  simp only [readR,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma read_lift (c : α → ℤ) (z : α → ι → ℤ) :
    lift (readZ c z) = readR c (fun k => lift (z k)) := by
  funext i
  rw [readR_at,lift,readZ_at,Int.cast_sum]
  simp only [Int.cast_mul,lift]

lemma read_linear (c : α → ℤ) (L : (ι → ℝ) →ₗ[ℝ] (κ → ℝ)) (x : α → ι → ℝ) :
    readR c (fun i => L (x i)) = L (readR c x) := by
  simp only [readR,map_sum,map_smul]

lemma readR_add (c : α → ℤ) (x y : α → ι → ℝ) :
    readR c (fun i => x i+y i) = readR c x + readR c y := by
  simp only [readR,smul_add,sum_add_distrib]

omit [Fintype α] in
lemma sendZ_at (R : Matrix α β ℤ) (z : β → ι → ℤ) (i : ι) (r : α) :
    sendZ R z r i = R.mulVec (fun k => z k i) r :=
  readZ_at _ _ _

omit [Fintype α] in
lemma sendR_at (R : Matrix α β ℤ) (x : β → ι → ℝ) (i : ι) (r : α) :
    sendR R x r i = (real R).mulVec (fun k => x k i) r :=
  readR_at _ _ _

lemma combine_eq (R : Matrix α β ℤ) (c : α → ℤ) (z : β → ι → ℤ) :
    readZ c (sendZ R z) = readZ (fun k => ∑ r, c r * R r k) z := by
  funext i
  simp only [readZ_at,sendZ,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma combine_eq_real (R : Matrix α β ℤ) (c : α → ℤ) (z : β → ι → ℝ) :
    readR c (sendR R z) = readR (fun k => ∑ r, c r * R r k) z := by
  funext i
  simp only [readR_at,sendR,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

end Cubes.Count
end FourTerm
