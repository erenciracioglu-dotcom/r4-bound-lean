module

public import FourTermBound.DVDeckBlock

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

namespace Block
variable {γ : Type} [Fintype γ] [DecidableEq γ]

variable {M : Matrix γ γ ℝ} {v : α × γ → ℝ} {t : β × γ → ℝ}

def action (M : Matrix γ γ ℝ) (v : α × γ → ℝ) (p : α × γ) :=
  ∑ j, M p.2 j * v (p.1,j)

def copies (α : Type) [DecidableEq α] (M : Matrix γ γ ℝ) : Matrix (α × γ) (α × γ) ℝ :=
  Matrix.reindex (Equiv.prodComm _ _) (Equiv.prodComm _ _) (blockDiagonal fun _ => M)

omit [DecidableEq γ] in
lemma copies_apply (M : Matrix γ γ ℝ) (v : α × γ → ℝ) :
    (copies α M).mulVec v = action M v := by
  funext p
  simp [copies,action,Matrix.reindex_apply,blockDiagonal_apply,mulVec,dotProduct,
    Fintype.sum_prod_type,ite_mul]

lemma copies_det (α : Type) [DecidableEq α] [Fintype α] (M : Matrix γ γ ℝ) :
    |(copies α M).det| = |M.det| ^ Fintype.card α := by
  rw [copies,det_reindex_self,det_blockDiagonal,prod_const,card_univ,abs_pow]

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
lemma act_add (M : Matrix γ γ ℝ) (u v : α × γ → ℝ) :
    action M (u+v) = action M u + action M v := by
  funext p
  simp only [action,Pi.add_apply,mul_add,sum_add_distrib]

omit [Fintype α] [DecidableEq α] in
lemma commute (B : Matrix α β ℤ) (M : Matrix γ γ ℝ) (v : β × γ → ℝ) (i : γ) :
    (real B).mulVec (take (action M v) i) =
      take (action M ((real (wide γ B)).mulVec v)) i := by
  funext k
  change _ = ∑ j, M i j * take ((real (wide γ B)).mulVec v) j k
  simp_rw [take_real]
  simp only [take,action,mulVec,dotProduct,Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => mul_left_comm _ _ _

omit [DecidableEq α] in
lemma out_act (A : Matrix α α ℤ) (B : Matrix α β ℤ) (M : Matrix γ γ ℝ)
    (v : α × γ → ℝ) (t : β × γ → ℝ) (i : γ) :
    mapOut A B (take (action M v) i) (take (action M t) i) =
      take (action M (mapOut (wide γ A) (wide γ B) v t)) i := by
  rw [mapOut,mapOut,act_add,take_add,commute,commute]

end Block
end Cover
end FiberSum
end FourTerm
