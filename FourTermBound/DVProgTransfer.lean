module

public import FourTermBound.DVProgWindow
public import FourTermBound.DVProgRotate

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

variable {Q : Quad d} {P : Tile.Pulse}

variable {W : Padded I → ℝ} {a : Padded I → Pt I.n} {f : Pt I.n → ℝ}

lemma Proper.image (h : Proper I V M) (hr : r ≤ 8) (c : Pt I.n) :
    Set.InjOn (point I V c) (box M r) :=
  fun _ hu _ hv he => h.unique hu hr hv hr he

lemma Realizes.support (h : Realizes I V M b c Q P f) (hp : Proper I V M)
    (ha : ∀ x, pad I (a x) = x) (W : Padded I → ℝ) :
    ∑ x, W x*f (a x) =
      ∑ v ∈ box M (1+slack b), W (point I V c v)*f (a (point I V c v)) := by
  let B := box M (1+slack b)
  have hs : ∑ x, W x*f (a x) = ∑ x ∈ B.image (point I V c), W x*f (a x) := by
    symm
    apply sum_subset (subset_univ _)
    intro x _ hx
    rw [h.outside,mul_zero]
    intro v hv he
    rw [ha] at he
    exact hx (mem_image.mpr ⟨v,hv,he.symm⟩)
  rw [hs,sum_image (hp.image (by linarith only [slack_le b] : 1+slack b ≤ 8) c)]

lemma Realizes.gain (h : Realizes I V M b c Q P f) (hp : Proper I V M)
    (ha : ∀ x, pad I (a x) = x) (hw : ∀ x, |W x| ≤ 1) (hf : ∀ x, |f x| ≤ 1) :
    |readSum I V M c Q W P| ≤ |∑ x, W x*f (a x)| + (shell M b).card := by
  let R (v) := W (point I V c v)*f (a (point I V c v))
  have hv : readSum I V M c Q W P = ∑ v ∈ box M 1, R v := by
    apply sum_congr rfl
    intro v hh
    unfold R
    rw [h.value _ _ hh (ha _)]
  have he : |∑ v ∈ shell M b, R v| ≤ ((shell M b).card:ℝ) := by
    apply (abs_sum_le_sum_abs _ _).trans
    have hh (v) : |R v| ≤ 1 := by
      unfold R
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf _)).trans (hw _)
    exact (sum_le_sum (s:=shell M b) fun v _ => hh v).trans_eq (by simp)
  have ht := sum_sdiff (f:=R) (box_mono (M:=M)
    (show (1:ℝ) ≤ 1+slack b from le_add_of_nonneg_right (slack_pos b).le))
  rw [hv,h.support hp ha]
  change |∑ v ∈ box M 1, R v| ≤ |∑ v ∈ box M (1+slack b), R v| + _
  have hi := abs_sub (∑ v ∈ box M (1+slack b), R v) (∑ v ∈ shell M b, R v)
  have hd : (∑ v ∈ box M (1+slack b), R v) - (∑ v ∈ shell M b, R v) =
      ∑ v ∈ box M 1, R v := by rw [← ht,shell,add_sub_cancel_left]
  rw [hd] at hi
  exact hi.trans (add_le_add le_rfl he)

end DG.Progression
end FourTerm
