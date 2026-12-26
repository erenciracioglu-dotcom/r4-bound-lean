module

public import FourTermBound.DVProgCounts
public import FourTermBound.DVDASkew

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

open Skew
variable {a b' c' : Pt d → ℂ}

lemma box_add (hu : u ∈ box M s) (hv : v ∈ box M r) : u+v ∈ box M (s+r) := by
  apply mem.mpr
  intro i
  rw [Pi.add_apply,Int.cast_add,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (mem.mp hu i) (mem.mp hv i))

lemma box_neg (hu : u ∈ box M s) : -u ∈ box M s := by
  apply mem.mpr
  intro i
  rw [Pi.neg_apply,Int.cast_neg,abs_neg]
  exact mem.mp hu i

lemma double_box (hu : u ∈ box M 1) (hv : v ∈ box M 1) : u+v ∈ box M 2 :=
  box_mono (by norm_num : (1:ℝ)+1 ≤ 2) (box_add hu hv)

lemma triple_box (hu : u ∈ box M 2) (hv : v ∈ box M 1) : u-v ∈ box M 3 := by
  rw [sub_eq_add_neg]
  exact box_mono (by norm_num : (2:ℝ)+1 ≤ 3) (box_add hu (box_neg hv))

lemma triple_count (M : Fin d → ℕ) :
    ((box M 3).card:ℝ) ≤ 3^d * (box M 1).card := by
  simpa only [show (1:ℝ)+2 = 3 by norm_num] using outer_count M (by norm_num : (0:ℝ) ≤ 2)

lemma domain (h : ∀ x, c' x ≠ 0 → x ∈ box M 2) : Domain (box M 1) (box M 3) c' where
  sub := box_mono (by norm_num)
  shift x hx y hy := by simpa only [add_sub_cancel_left] using triple_box (h _ hy) hx
  add x hx y hy := by
    simpa only [sub_neg_eq_add,sub_add_cancel] using triple_box (h _ hy) (box_neg hx)
  pair x hx y hy := triple_box (box_mono (by norm_num : (1:ℝ) ≤ 2) hy) hx
  twice x hx y hy := triple_box (double_box hy hy) hx
  unique x _ y _ he := by
    ext i
    have hh := congrFun he i
    simp only [Pi.add_apply] at hh
    omega

end DG.Progression
end FourTerm
