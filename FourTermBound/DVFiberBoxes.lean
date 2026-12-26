module

public import FourTermBound.DVFiberIndex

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

variable {D : β → ℝ} {r : ℝ} {s : Finset (β → ℤ)} {v : β → ℤ}

def interval (w : ℝ) := Icc (-⌊w⌋) ⌊w⌋
def box (D : β → ℝ) (r : ℝ) := Fintype.piFinset fun i => interval (r*D i)

lemma box_mem : x ∈ box D r ↔ ∀ i, |(x i:ℝ)| ≤ r*D i := by
  rw [box,Fintype.mem_piFinset]
  exact forall_congr' fun i => by
    rw [interval,mem_Icc,← abs_le,Int.le_floor,Int.cast_abs]

lemma interval_count (w : ℝ) (hw : 1 ≤ w) : ((interval (5*w)).card:ℝ) ≤ 11*w := by
  rw [interval,Int.card_Icc]
  have hh : 0 ≤ ⌊5*w⌋ := Int.floor_nonneg.mpr (by linarith)
  have he : 0 ≤ ⌊5*w⌋+1- -⌊5*w⌋ := by omega
  have h : ((↑(⌊5*w⌋+1- -⌊5*w⌋).toNat:ℤ):ℝ) ≤ 11*w := by
    rw [Int.toNat_of_nonneg he]
    push_cast
    linarith only [Int.floor_le (5*w),hw]
  rwa [Int.cast_natCast] at h

lemma count_box (hD : ∀ i, 1 ≤ D i) :
    ((box D 5).card:ℝ) ≤ 11^Fintype.card β * ∏ i, D i := by
  rw [box,Fintype.card_piFinset,Nat.cast_prod]
  apply (prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => interval_count _ (hD i))).trans
  rw [prod_mul_distrib,prod_const,card_univ]

lemma add_box (hx : x ∈ box D r) (hv : ∀ i, |(v i:ℝ)| ≤ D i) :
    x+v ∈ box D (r+1) := by
  rw [box_mem]
  intro i
  rw [Pi.add_apply,Int.cast_add,add_mul,one_mul]
  exact (abs_add_le _ _).trans (add_le_add (box_mem.mp hx i) (hv i))

lemma sub_box (hx : x ∈ box D r) (hv : ∀ i, |(v i:ℝ)| ≤ D i) :
    x-v ∈ box D (r+1) := by
  rw [sub_eq_add_neg]
  exact add_box hx (fun i => by simpa using hv i)

end FiberSum
end FourTerm
