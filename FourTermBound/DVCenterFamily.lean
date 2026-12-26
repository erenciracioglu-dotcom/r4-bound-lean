module

public import FourTermBound.DVDNFamily

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DN MeasureTheory
attribute [local irreducible] K E B P T rank

/-- The uniform inverse lemma is separate. Here a common law
at each center has the one-site average of DN §4, the density
and comparison properties of §3, and the DS implication. No
productive fraction or choice of center is assumed. -/
def ToFamily (C : ℕ) (δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
    (call : Call p C δ w t I f U),
    ∃ F : DN.Family p w U, F.Compares call ∧ ∀ᵐ y ∂F.ν, F.Works call y

variable {C : ℕ} {c δ : ℝ}

theorem ToFamily.tilt (h : ToFamily C δ) (hδ : 0 < δ) (ht : δ ≤ 1/2) : ToTilt C δ := by
  intro p w t I f d U call
  obtain ⟨F,hm,hw⟩ := h _ _ _ _ _ _ _ call
  obtain ⟨y,hy,hg⟩ := F.select call hδ ht hm hw
  exact ⟨F.atlas y,F.law y,hg,hy.2.2⟩

theorem family_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hd : δ ≤ c/4) (di : DI.Uniform C c) (h : ToFamily C δ) : Claim :=
  tilt_conditional hC hc hc' hδ hd di (h.tilt hδ (by linarith only [hd,hc']))

end FourTerm
