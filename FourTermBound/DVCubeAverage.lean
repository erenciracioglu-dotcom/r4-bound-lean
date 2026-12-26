module

public import FourTermBound.DVShiftAverage
public import FourTermBound.DVCubeRule
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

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

lemma weighted [IsProbabilityMeasure ν] (Q : Rule β) (g : β → ℂ) {f : β → α → ℝ}
    {w : β → ℝ} {r : ℝ} {z : ℂ}
    (h : ∀ i ∈ Q.nodes, Expected ν (f i) (w i))
    (he : ∀ᵐ x ∂ν, ‖Q.capply (fun i => g i * f i x) - z‖ ≤ r) :
    ‖Q.capply (fun i => g i * w i) - z‖ ≤ r := by
  have hi : ∀ i ∈ Q.nodes, Integrable (fun x => (Q.weight i:ℂ) * (g i * f i x)) ν :=
    fun i h' => (((h i h').finite.ofReal.const_mul (g i))).const_mul (Q.weight i:ℂ)
  have ht := norm_integral_le_of_norm_le_const he
  unfold Rule.capply at *
  rw [integral_sub (integrable_finsetSum _ hi) (integrable_const z),
    integral_const,probReal_univ,one_smul,mul_one,integral_finsetSum _ hi] at ht
  have eq (i) (hi : i ∈ Q.nodes) :
      (∫ x, (Q.weight i:ℂ) * (g i * f i x) ∂ν) = (Q.weight i:ℂ) * (g i * w i) := by
    rw [integral_const_mul,integral_const_mul,integral_complex_ofReal,(h i hi).value]
  rw [sum_congr rfl eq] at ht
  exact ht

end Expected

namespace DM
namespace Cube

variable {κ ι : Type} [Fintype κ] {d : ℕ} {W : Kernel d}
  {v : Option ι → κ → ℤ} {f m : Space W κ → ℝ}

/-- Averaging over shifts that fix every vertex in real coordinates.
No identification of the image lattice with the full ambient lattice. -/
def FiberMean (v : Option ι → κ → ℤ) (f m : Space W κ → ℝ) :=
  ∃ ν : Measure (Space W κ), IsProbabilityMeasure ν ∧
    (∀ᵐ Z ∂ν, Fixed Z v) ∧ ∀ X, Expected ν (fun Z => f (X+Z)) (m X)

theorem FiberMean.transfer {α : Type} {r : ℝ} (h : FiberMean v f m)
    (Q : Rule α) (X : α → Space W κ) (g : α → ℂ)
    (he : ∀ Z, Fixed Z v → ‖Q.capply (fun i => g i * f (X i + Z)) -
      Q.capply (fun i => g i * f (X i))‖ ≤ r) :
    ‖Q.capply (fun i => g i * f (X i)) - Q.capply (fun i => g i * m (X i))‖ ≤ r := by
  obtain ⟨ν,hν,hz,hx⟩ := h
  rw [norm_sub_rev]
  exact Expected.weighted Q g (fun i _ => hx (X i)) (hz.mono he)

end Cube
end DM
end FourTerm
