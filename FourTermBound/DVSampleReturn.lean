module

public import FourTermBound.DVTrackedAtlas
public import FourTermBound.DVFromReturn
public import FourTermBound.DVDensityLaw

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
attribute [local irreducible] K E B P T rank

/-- DS for the actual finite sampler. Both the real constants and
the designated pairs are read from the particular draw. -/
def SampleReturn (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U), ((DL.selected p w U.W).atlas call).ActualReturn call

variable {C : ℕ} {c δ : ℝ}

theorem SampleReturn.densities (h : SampleReturn C δ) : ToDensities C δ := by
  intro p w t I f d U call
  let S := (DL.selected p w U.W).atlas call
  exact ⟨S.actualDensities call,S.sufficient call (h p w t I f d U call)⟩

theorem sampler_return_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : SampleReturn C δ) : Claim :=
  density_conditional hC hc hc' hδ hd di h.densities

end FourTerm
