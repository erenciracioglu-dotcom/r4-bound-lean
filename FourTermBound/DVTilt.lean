module

public import FourTermBound.DVDNCompare

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT DN
attribute [local irreducible] K E B P T rank

/-- The needed consequences of DN's density construction and
the DS return hypothesis on the same law. No rank, injectivity,
or frequency of productive paths is postulated. -/
def ToTilt (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U),
    ∃ (A : DN.Chart p w U) (Q : Rule (Drawn A)),
      (1-δ/4)*t ≤ Q.apply (mean f) ∧
      Dominated call Q ∧ Compare call Q ∧ Returns Q

variable {C : ℕ} {c δ : ℝ}

theorem ToTilt.marginal (h : ToTilt C δ) (hδ : 0 < δ) (ht : δ ≤ 1/2) :
    ToMarginal C δ := by
  intro p w t I f d U call
  obtain ⟨A,Q,hm,hd,he,hr⟩ := h _ _ _ _ _ _ _ call
  exact ⟨A,Q,productive_fraction call hδ ht hd hm,Compare.trials call he,hr⟩

theorem tilt_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : ToTilt C δ) : Claim :=
  marginal_conditional hC hc hc' hδ hd di (h.marginal hδ (by linarith only [hd,hc']))

end FourTerm
