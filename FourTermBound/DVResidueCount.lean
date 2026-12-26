module

public import FourTermBound.DVAllDigits
public import FourTermBound.DVDigitBound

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

/-- CY §4 in the finite congruence form needed in §5. The rows may have
unbounded coefficients, including nonunit nonzero denominators. -/
theorem ratios : Ratios := by
  intro p e b n r A B hp hr
  rw [← pow_mul,mul_comm, pow_mul]
  exact digit_iteration hp e _ (first_digit hp hr e) b A B

end CY

theorem frame_conditional {C : ℕ} {c δ : ℝ}
    (hC : 100000 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (frames : CY.Frames)
    (forward : ToMod C c δ) : Claim :=
  diagonal_conditional hC hc hc' hδ hδ' frames CY.ratios forward

end FourTerm
