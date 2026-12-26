module

public import FourTermBound.DVDNCenters

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DN MeasureTheory
attribute [local irreducible] K E B P T rank

/-- A coefficient chart with its real density, comparison integrals
and the return implication for the actual finite tilt. No estimate
on the sampled law, its normalization or its rank is assumed. -/
def ToDensities (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U),
    ∃ F : DN.Densities p w U,
      ∀ᵐ y ∂F.ν, (F.lift y).Mixed call ∧ Returns ((F.lift y).law call)

variable {C : ℕ} {c δ : ℝ}

theorem ToDensities.family (h : ToDensities C δ) : ToFamily C δ := by
  intro p w t I f d U call
  obtain ⟨F,hF⟩ := h _ _ _ _ _ _ _ call
  exact ⟨F.family call,F.compares call,hF.mono fun y hy => F.works call y hy.1 hy.2⟩

theorem density_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : ToDensities C δ) : Claim :=
  family_conditional hC hc hc' hδ hd di h.family

end FourTerm
