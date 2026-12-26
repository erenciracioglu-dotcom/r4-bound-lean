module

public import FourTermBound.DVOrbitAlignment
public import FourTermBound.DVSampleFits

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



def Factored (S : Atlas p w U) (call : Call p C δ w t I f U) :=
  ∀ᵐ y ∂(S.actualDensities call).ν, factorization (S.draw call y)

lemma with_factors (h : S.Factored call) : S.Aligned call :=
  h.mono fun _ hh => hh.align call

end Atlas
end DN

/-- A sample-only version of DS on the actual coefficient law.
All size and family conditions on the factors are tested at the
integer points of the input slice. -/
def SampleFactors (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U), ((DL.selected p w U.W).atlas call).Factored call

variable {C : ℕ} {c δ : ℝ}

theorem SampleFactors.aligned (h : SampleFactors C δ) : SampleAlignment C δ := by
  intro p w t I f d U call
  exact ((DL.selected p w U.W).atlas call).with_factors call (h p w t I f d U call)

theorem sample_factors_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : SampleFactors C δ) : Claim :=
  aligned_sample_conditional hC hc hc' hδ hd di h.aligned

end FourTerm
