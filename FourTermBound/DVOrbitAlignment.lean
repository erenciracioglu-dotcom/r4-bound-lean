module

public import FourTermBound.DVSignedSamples
public import FourTermBound.DVQuiet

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


def Aligned (S : Atlas p w U) (call : Call p C δ w t I f U) :=
  ∀ᵐ y ∂(S.actualDensities call).ν, alignment (S.draw call y)

lemma with_alignment (ha : S.Aligned call) : S.Signed call :=
  ha.mono fun _ h => matching_lists call h.matching

end Atlas
end DN

/-- The remaining orbit matching input on the exact sampler.
The test must have oscillation above a quarter of the winning
threshold, and the site function must have both signs. -/
def SampleAlignment (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U), ((DL.selected p w U.W).atlas call).Aligned call

variable {C : ℕ} {c δ : ℝ}

theorem SampleAlignment.signed (h : SampleAlignment C δ) : SignedSamples C δ := by
  intro p w t I f d U call
  exact ((DL.selected p w U.W).atlas call).with_alignment call (h p w t I f d U call)

theorem aligned_sample_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : SampleAlignment C δ) : Claim :=
  sample_lists_conditional hC hc hc' hδ hd di h.signed

end FourTerm
