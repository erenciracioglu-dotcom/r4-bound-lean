module

public import FourTermBound.DVExpected
public import FourTermBound.DVFiniteLaw
public import FourTermBound.DVPolarSpace

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open MeasureTheory
namespace Expected
variable {α β : Type} [MeasurableSpace α] {ν : Measure α}

lemma rule (Q : Rule β) {g : β → α → ℝ} {w : β → ℝ}
    (h : ∀ i ∈ Q.nodes, Expected ν (g i) (w i)) :
    Expected ν (fun z => Q.apply (fun i => g i z)) (Q.apply w) := by
  have hi : ∀ i ∈ Q.nodes, Integrable (fun x => Q.weight i * g i x) ν :=
    fun i h' => ((h i h').mul (Q.weight i)).finite
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold Rule.apply
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i h' => ((h i h').mul (Q.weight i)).value

lemma close_to [IsProbabilityMeasure ν] {g : α → ℝ} {w r c : ℝ}
    (h : Expected ν g w) (he : ∀ x, |g x-c| ≤ r) : |w-c| ≤ r := by
  have h₁ : ∀ x, c-r ≤ g x := fun x => by linarith only [(abs_le.mp (he x)).1]
  have h₂ : ∀ x, g x ≤ c+r := fun x => by linarith only [(abs_le.mp (he x)).2]
  have hh := integral_mono (integrable_const _) h.finite h₁
  have ht := integral_mono h.finite (integrable_const _) h₂
  rw [integral_const,probReal_univ,one_smul,h.value] at hh ht
  rw [abs_le]
  constructor <;> linarith only [hh,ht]

end Expected

namespace DM
variable {κ : Type} {d : ℕ} {W : Kernel d}

/-- The single translation-averaging identity needed from the
chart measure formula. Representatives live in the real subspace. -/
def ShiftMean (f : Space W κ → ℝ) (m : ℝ) :=
  ∃ ν : Measure (Space W κ), IsProbabilityMeasure ν ∧
    ∀ X, Expected ν (fun Y => f (X+Y)) m

theorem ShiftMean.transfer {f : Space W κ → ℝ} {m r : ℝ} (h : ShiftMean f m)
    {α : Type} (Q : Rule α) (X : α → Space W κ) (g : α → ℝ)
    (he : ∀ Y, |Q.apply (fun i => g i * f (X i + Y)) -
      Q.apply (fun i => g i * f (X i))| ≤ r) :
    |Q.apply (fun i => g i * f (X i)) - m * Q.apply g| ≤ r := by
  obtain ⟨ν,hν,h⟩ := h
  have hx : Expected ν (fun Y => Q.apply (fun i => g i * f (X i + Y))) (m * Q.apply g) := by
    rw [← Q.mul]
    apply Expected.rule
    intro i _
    rw [mul_comm m]
    exact (h (X i)).mul (g i)
  rw [abs_sub_comm]
  exact hx.close_to he

end DM
end FourTerm
