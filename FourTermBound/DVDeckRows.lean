module

public import FourTermBound.DVDeckBlock
public import Mathlib.MeasureTheory.Integral.Pi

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

def flatten (α γ : Type) : (γ → α → ℝ) ≃ᵐ (α × γ → ℝ) where
  toFun v p := v p.2 p.1
  invFun := take
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    exact Measurable.of_eval fun p => (measurable_pi_apply p.1).comp
      (measurable_pi_apply (X:=fun _ => α → ℝ) p.2)
  measurable_invFun := by
    exact Measurable.of_eval fun i => Measurable.of_eval fun k => measurable_pi_apply (k,i)

theorem flat_volume (α γ : Type) [Fintype α] [Fintype γ] :
    MeasurePreserving (flatten α γ) volume volume := by
  refine ⟨(flatten _ _).measurable,Eq.symm ?_⟩
  apply Measure.pi_eq
  intro s hs
  have he : (flatten α γ) ⁻¹' (Set.univ.pi s) = Set.univ.pi fun i => Set.univ.pi fun k =>
      s (k,i) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_univ_pi,Prod.forall]
    exact ⟨fun h i k => h k i,fun h k i => h i k⟩
  rw [Measure.map_apply (flatten _ _).measurable (MeasurableSet.univ_pi hs),he,
    Fintype.prod_prod_type,Finset.prod_comm]
  exact (Measure.pi_pi (fun _ : γ => (volume : Measure (α → ℝ))) _).trans
    (prod_congr rfl fun i _ => Measure.pi_pi _ _)

omit [DecidableEq α] [DecidableEq γ] in
theorem separate (f : γ → (α → ℝ) → ℝ) :
    (∫ x : α × γ → ℝ, ∏ i, f i (take x i)) = ∏ i, ∫ y, f i y := by
  refine ((flat_volume α γ).integral_comp' _).symm.trans ?_
  exact integral_fintype_prod_eq_prod (μ:=fun _ => volume) f

end Block
end Cover
end FiberSum
end FourTerm
