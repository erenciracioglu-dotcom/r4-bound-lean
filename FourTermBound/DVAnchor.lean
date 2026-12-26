module

public import FourTermBound.DVPolarSpace

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid
variable {κ : Type} {d : ℕ} {I : Box} {U : Fiber I d} {W : Kernel d}

lemma read_inside [Fintype κ] (X : Space W κ) (w : κ → ℤ) :
    W.mem (readAt X.val w) := by
  intro i
  have h (s t : κ) : ∑ j, (W.rows i j:ℝ)*X.val s t j = 0 := inside X s t i
  simp only [rowValue,readAt,mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro s _
  rw [sum_comm]
  apply sum_eq_zero
  intro t _
  simp only [mul_left_comm (↑(W.rows i _):ℝ) ((w s:ℝ)*w t),← mul_sum,h,mul_zero]

variable [DecidableEq κ] {o : κ}

def constantAt (o : κ) {x : Vec d} (hx : W.mem x) : Space W κ := by
  refine ⟨fun s t => if s = o ∧ t = o then x else 0,?_,?_⟩
  · intro s t
    dsimp only
    split
    · exact hx
    intro j
    simp [rowValue]
  intro s t
  dsimp only
  simp only [and_comm]

def independentOfRoot (o : κ) (f : Space W κ → ℝ) :=
  ∀ X Y : Space W κ, (∀ s t, (s ≠ o ∨ t ≠ o) → X.val s t = Y.val s t) → f X = f Y

variable [Fintype κ] {w : κ → ℤ}

def pin (o : κ) (X : Space W κ) (w : κ → ℤ) : Space W κ :=
  X - constantAt o (read_inside X w)

lemma pin_zero (X : Space W κ) (hw : w o = 1) : readAt (pin o X w).val w = 0 := by
  funext j
  change (∑ s, ∑ t, (w s:ℝ)*w t*
    (X.val s t j - (if s = o ∧ t = o then readAt X.val w else 0) j)) = 0
  simp only [ite_apply,Pi.zero_apply,mul_sub,mul_ite,mul_zero,sum_sub_distrib]
  change readAt X.val w j - _ = 0
  simp [ite_and,hw]

omit [Fintype κ] in
lemma constant_read {x : Vec d} (hx : W.mem x) (o : κ) : (constantAt o hx).val o o = x := by
  simp [constantAt]

lemma pin_same {f : Space W κ → ℝ} (h : independentOfRoot o f)
    (X Y : Space W κ) (w : κ → ℤ) : f (X+pin o Y w) = f (X+Y) := by
  apply h
  intro s t hs
  have h' : ¬ (s=o ∧ t=o) := by tauto
  change X.val s t + (Y.val s t - (if s=o ∧ t=o then readAt Y.val w else 0)) =
    X.val s t + Y.val s t
  rw [ite_eq_right h',sub_zero]

end DM
end FourTerm
