module

public import FourTermBound.DVCubeImages
public import Mathlib.Tactic.IntervalCases

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
open DM DM.Cube
variable {α κ : Type} [Fintype α] {n j q : ℕ} {X : Data n j}

abbrev Pair (j : ℕ) := {p : Fin j × Fin j // p.1 < p.2}
abbrev Pos (j : ℕ) := Var j ⊕ Pair j

lemma pos_card (hj : j ≤ 3) : Fintype.card (Pos j) = 1+j+j.choose 2 := by
  interval_cases j <;> decide

def gather (f : Tensor j → ℤ) : Pos j → ℤ
  | .inl none => f (none,none)
  | .inl (some i) => f (none,some i) + f (some i,none) + f (some i,some i)
  | .inr p => f (some p.val.1,some p.val.2) + f (some p.val.2,some p.val.1)

def collect (j : ℕ) : (Tensor j → ℤ) →+ (Pos j → ℤ) where
  toFun := gather
  map_zero' := by
    funext i
    rcases i with (_|i)|p <;> simp [gather]
  map_add' x y := by
    funext i
    rcases i with (_|i)|p <;> simp [gather] <;> ring

def separate (b : Pos j → ℤ) : Tensor j → ℤ
  | (none,i) => b (.inl i)
  | (some _,none) => 0
  | (some i,some l) => if h : i < l then b (.inr ⟨(i,l),h⟩) else 0

lemma collect_lift (b : Pos j → ℤ) : collect j (separate b) = b := by
  funext i
  change gather _ _ = _
  rcases i with (_|i)|⟨⟨i,l⟩,h⟩
  · rfl
  · simp [gather,separate]
  change i < l at h
  simp [gather,separate,h,not_lt_of_ge h.le]

/-- Squarefree coefficients in the Boolean variables. Ordered input
arrays allow both orientations of a mixed monomial with the same image. -/
def square (X : Data n j) := (collect j).comp (pull X)

theorem square_cover (h : Duals X q) : Covers (square X).range (q^2) := by
  intro b
  obtain ⟨a,ha⟩ := AddMonoidHom.mem_range.mp (pull_cover h (separate b))
  exact AddMonoidHom.mem_range.mpr ⟨a,by
    rw [square,AddMonoidHom.comp_apply,ha,map_nsmul,collect_lift]⟩

theorem containment (h : Full X) :
    Covers (linear X).range (index X^2) ∧ Covers (square X).range (index X^2) := by
  have he := index_duals h
  exact ⟨by rw [sq]; exact (linear_cover he).mult _,square_cover he⟩

lemma size_index (hj : j ≤ 3) (h : Full X) :
    (square X).range.index ∣ index X ^ (2*(1+j+j.choose 2)) := by
  rw [pow_mul,← pos_card hj]
  exact (containment h).2.index_dvd

end Cubes
end FourTerm
