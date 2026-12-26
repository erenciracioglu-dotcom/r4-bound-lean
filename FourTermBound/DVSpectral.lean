module

public import FourTermBound.DVPrepared
public import FourTermBound.DVProfileBound
public import FourTermBound.DVFejer

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {C : ℕ} {c δ : ℝ}

theorem spectral_conditional (hC : 100 ≤ C) (hc : 0 < c) (hc' : c ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (count : DJ.Counting C) (align : DJ.Modulus C)
    (forward : ToDT C c δ) : Claim :=
  dk_conditional hC hc hc' hδ hδ'
    (DJ.comparison_of_spectra hC (Fejer.vertical hC) count align) forward

end FourTerm
