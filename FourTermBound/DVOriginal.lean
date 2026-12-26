module

public import FourTermBound.DVDSActual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT

attribute [local irreducible] K E B P T rank

/-- What remains after the return step. The forecast is on the
original intervals of DS, before choosing any of the 32 auxiliary
coordinates or substituting integer labels from a thinner slice. -/
def ToOriginal (C : ℕ) (c δ : ℝ) : Prop :=
  ∀ (p : ℕ) (w t : ℝ) (I : Box) (f : Pt I.n → ℝ) (d : ℕ) (U : Fiber I d)
      (call : Call p C δ w t I f U),
    ∃ (m k : ℕ) (S : Setup p w U m k) (O : Outputs S) (M : Modular O)
      (hg : GroupSize C t m k) (J : DS.Long O) (W : DS.Model O) (G : DS.Factors O),
      U.W.mem S.b ∧ Nonempty (DL.Axes O) ∧ G.limited J ∧
        exp (-(B p^5))/4 ≤ W.score J M call.forecast.large (enough_pairs call O hg)
          (fun i => f i-(1+c)*t) (G.read M)

variable {C : ℕ} {c δ : ℝ}

theorem ToOriginal.repaired (h : ToOriginal C c δ) : ToRepaired C c δ := by
  intro p w t I f d U call
  obtain ⟨m,k,S,O,M,hg,J,W,G,ht,ha,hb,hs⟩ := h _ _ _ _ _ _ _ call
  exact ⟨m,k,S,O,M,hg,W.repaired J G M call hg ht ha hb hs⟩

theorem original_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (forward : ToOriginal C c δ) : Claim :=
  repaired_conditional hC hc hc' hδ hδ' forward.repaired

end FourTerm
