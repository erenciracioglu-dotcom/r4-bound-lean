module

public import FourTermBound.DVAtlasLists
public import FourTermBound.DVSampleReturn
public import FourTermBound.DVSimpleLists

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

def Signed (S : Atlas p w U) (call : Call p C δ w t I f U) :=
  ∀ᵐ y ∂(S.actualDensities call).ν, SignedLists (S.draw call y) (finalBudget p w)

theorem signed_suffices (h : S.Signed call) : S.ActualReturn call := by
  obtain ⟨hl,he⟩ := final_large S.reference.big w
  exact S.lists_suffice call (h.mono fun _ hs =>
    hs.all_cases ((budget_ge p w).trans hl) he)

end Atlas
end DN

/-- DS on samples, before comparison with the forecast. This input
has no hypothesis on any integrals against that forecast. -/
def SignedSamples (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U), ((DL.selected p w U.W).atlas call).Signed call

variable {C : ℕ} {c δ : ℝ}

theorem SignedSamples.sampler_return (h : SignedSamples C δ) : SampleReturn C δ := by
  intro p w t I f d U call
  exact ((DL.selected p w U.W).atlas call).signed_suffices call (h p w t I f d U call)

theorem sample_lists_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : SignedSamples C δ) : Claim :=
  sampler_return_conditional hC hc hc' hδ hd di h.sampler_return

end FourTerm
