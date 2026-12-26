module

public import FourTermBound.DVCXCorrect
public import FourTermBound.DVCXShift

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory
namespace CX
open scoped Pointwise
variable {m a b k : ℕ} {r C : ℝ} {H : Pencil a b m} {A : Hess m}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {D : Fin b → Vec a}


def cubeLaw (m : ℕ) : Measure (Vec m) := volume.restrict (Set.Icc 0 1)

lemma meas_values (P : Fin a → Form m) : Measurable (values P) := by
  apply Measurable.of_eval
  intro i
  unfold values Form.eval
  fun_prop

lemma meas_mat (D : Fin b → Vec a) : Measurable (DT.mat D) := by
  apply Measurable.of_eval
  intro i
  unfold DT.mat
  fun_prop

/-- The remaining analytic implication of CX §§2-3. The tests are jointly
Borel in every primary and additional measurement. The lower bound on
the pencil uses entrywise distance from sums of rank-one matrices. -/
def Translation : Prop :=
  ∀ (X : ℝ), 100 ≤ X → ∀ (a b m : ℕ), 0 < a → (a:ℝ)+b ≤ X → (m:ℝ) ≤ X →
    ∀ (P : Fin a → Form m) (Q : Fin b → Form m),
      Strong P Q (exp (X^2)) →
        ShiftControl (cubeLaw m) (values P) (values Q) (exp (-(X^80))) (exp (-(X^80)/3))

lemma Strong.increase (h : Strong P Q C) {C' : ℝ} (hh : C ≤ C') : Strong P Q C' :=
  fun x y r hr hl j => (h x y r hr hl j).trans (mul_le_mul_of_nonneg_right hh hr)

lemma empty_shifts {ν : Measure (Vec m)} {s ε : ℝ} (h : a = 0) (he : 0 ≤ ε) :
    ShiftControl ν (values P) (values Q) s ε := by
  intro v _ F _
  have hi : IsEmpty (Fin a) := by rw [h]; infer_instance
  have hz : v = 0 := Subsingleton.elim _ _
  simp only [evaluate,hz,zero_add,sub_self]
  exact he

end CX
end FourTerm
