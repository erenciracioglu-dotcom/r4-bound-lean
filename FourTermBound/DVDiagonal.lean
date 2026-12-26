module

public import FourTermBound.DVExceptional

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

def Frame (W : Inverse D) (p e r : ℕ) :=
  ∃ (R : Directions W (p^e) (Sstar a r)) (U : Fin (Sstar a r) → Pt (a+k)) (A : Fin k → Pt a),
    Nonempty (Diagonal R U (Dprime r)) ∧ Rich (p^e) (Dprime r) A U

/-- CY §§2–3 for the projected inverse with the spatial variables exposed. -/
def Frames : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (W : Inverse D) (p e : ℕ),
    0 < a → p.Prime → 0 < e → p^e ∣ D.M →
    Nstar a (a+(d+k)) + 2*j + 2*(a+(d+k))*(j+(n+s)) + 2 ≤ r →
    D.Good r → Frame W p e (a+(d+k))

theorem Frames.localMotion (f : Frames) (g : Ratios) : LocalMotion := by
  intro j s n a d k r D W p e ha hp he hd hr hg
  obtain ⟨R,U,A,⟨T⟩,hu⟩ := f _ _ _ _ _ _ _ D W p e ha hp he hd hr hg
  exact R.withTail A hp (T.tail hp ha (by omega) le_rfl hu g)

end CY
variable {C : ℕ} {c δ : ℝ}

theorem diagonal_conditional (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (frames : CY.Frames) (ratios : CY.Ratios)
    (forward : ToMod C c δ) : Claim :=
  local_conditional hC hc hc' hδ hδ' (frames.localMotion ratios) forward

end FourTerm
