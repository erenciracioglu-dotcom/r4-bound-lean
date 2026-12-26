module

public import FourTermBound.DVUniformSlice
public import FourTermBound.DVOriginal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

/-- The unit is N² on the single linear coordinate, N on each
factor of every designated pair. N is the square root of the sheet
scale. -/
def unit (R : Blocks n a l) (N : Vec a) (j : Fin n) :=
  if (R.index.symm j).2 = 0 then N (R.index.symm j).1^2 else N (R.index.symm j).1

def side (b : ℝ) (R : Blocks n a l) (N : Vec a) (j : Fin n) :=
  ⌊exp (-b)*unit R N j⌋₊

lemma unit_r (R : Blocks n a l) (N : Vec a) (i : Fin a) :
    unit R N (R.r i) = N i^2 := by simp [unit,Blocks.r]

lemma unit_x (R : Blocks n a l) (N : Vec a) (i : Fin a) (j : Fin l) :
    unit R N (R.x i j) = N i := by
  have ht : (⟨2*j.val+1,by omega⟩: Fin (2*l+1)) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp at this
  simp [unit,Blocks.x,ht]

lemma unit_y (R : Blocks n a l) (N : Vec a) (i : Fin a) (j : Fin l) :
    unit R N (R.y i j) = N i := by
  have ht : (⟨2*j.val+2,by omega⟩: Fin (2*l+1)) ≠ 0 := by
    intro he
    have := congrArg Fin.val he
    simp at this
  simp [unit,Blocks.y,ht]

lemma unit_bounds (hb : 100 ≤ b) {N : Vec a} (hN : ∀ i, exp (5*b) ≤ N i)
    (R : Blocks n a l) (j : Fin n) :
    exp (5*b) ≤ unit R N j ∧ unit R N j ≤ N (R.index.symm j).1^2 := by
  have hh := hN (R.index.symm j).1
  have hu := le_self_pow₀ ((one_le_exp (by linarith only [hb])).trans hh) (by decide : (2:ℕ) ≠ 0)
  unfold unit
  split
  · exact ⟨hh.trans hu,le_rfl⟩
  · exact ⟨hh,hu⟩

lemma side_long (hb : 100 ≤ b) {N : Vec a} (hN : ∀ i, exp (5*b) ≤ N i)
    (R : Blocks n a l) (j : Fin n) : exp (3*b) ≤ (side b R N j:ℝ) := by
  have hl := mul_le_mul_of_nonneg_left (unit_bounds hb hN R j).1 (exp_pos (-b)).le
  rw [← exp_add,show -b+5*b = 3*b+b by ring,exp_add] at hl
  have he : 1 ≤ exp (3*b) := one_le_exp (by linarith only [hb])
  have hh := Nat.lt_floor_add_one (exp (-b)*unit R N j)
  unfold side
  nlinarith only [hl,he,hh,show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]]

lemma side_short (hb : 100 ≤ b) {N : Vec a} (hN : ∀ i, exp (5*b) ≤ N i)
    (R : Blocks n a l) (j : Fin n) : (side b R N j:ℝ) ≤ N (R.index.symm j).1^2 := by
  obtain ⟨ha,hc⟩ := unit_bounds hb hN R j
  have hh := (exp_pos _).trans_le ha
  exact (Nat.floor_le (mul_nonneg (exp_pos _).le hh.le)).trans
    ((mul_le_of_le_one_left hh.le (exp_le_one_iff.mpr (by linarith only [hb]))).trans hc)

end DN
end FourTerm
