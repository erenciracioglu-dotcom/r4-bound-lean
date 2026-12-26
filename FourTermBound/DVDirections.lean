module

public import FourTermBound.DVRich

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace CY
open DQ
variable {j s n a d k m p e q : ℕ} {D : System j s n a d k} {W : Inverse D}

def Linearization (W : Inverse D) (p e r : ℕ) :=
  ∃ (R : Directions W (p^e) (Sstar a r)) (U : Fin (Sstar a r) → Pt (a+k)),
    Nonempty (Diagonal R U (Dprime r)) ∧ Strong p (r*Dprime r) a U

/-- The direction and block requirements of CY §2, without the correction matrix. -/
def Linearizations : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (W : Inverse D) (p e : ℕ),
    0 < a → p.Prime → 0 < e → p^e ∣ D.M →
    Nstar a (a+(d+k)) + 2*j + 2*(a+(d+k))*(j+(n+s)) + 2 ≤ r →
    D.Good r → Linearization W p e (a+(d+k))

theorem Linearizations.frames (f : Linearizations) : Frames := by
  intro j s n a d k r D W p e ha hp he hd hr hg
  obtain ⟨R,U,hT,hU⟩ := f _ _ _ _ _ _ _ D W p e ha hp he hd hr hg
  obtain ⟨A,hA⟩ := hU.rich hp (by unfold Dprime; positivity) (by omega) (by omega) e
  exact ⟨R,U,A,hT,hA⟩

end CY

theorem directions_conditional {C : ℕ} {c δ : ℝ}
    (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (directions : CY.Linearizations)
    (forward : ToMod C c δ) : Claim :=
  frame_conditional hC hc hc' hδ hδ' directions.frames forward

end FourTerm
