module

public import FourTermBound.DVPreparedList
public import FourTermBound.DVScalarBound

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

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS

open LiftLaw LiftLaw.ScalarWeight Segment
namespace Atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

def SampleLists (call : Call p C δ w t I f U) : Prop :=
  ∀ᵐ y ∂(S.actualDensities call).ν, Lists (S.draw call y) (finalBudget p w)

theorem at_final :
    ScalarBound (((S.actualDensities call).atlas y).real_size call) (S.draw call y)
      (finalBudget p w) := by
  obtain ⟨he,hm⟩ := final_allow call S.reference.big
  exact S.scalar_bound call y (final_large S.reference.big w).1 he hm

theorem lists_suffice (hs : S.SampleLists call) : S.ActualReturn call := by
  obtain ⟨hl,he⟩ := final_large S.reference.big w
  exact hs.mono fun y hy => lists_return ((budget_ge p w).trans hl) he (S.at_final call y) hy

end Atlas
end DN
end FourTerm
