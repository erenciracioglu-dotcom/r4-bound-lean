module

public import FourTermBound.DVXInverseTest
public import FourTermBound.DVXShift
public import FourTermBound.DVXShiftMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG DC
variable {J : Box} {b : ℝ} {D : ℕ} {W : Residue J → ℝ}

/-- The inverse theorem on the cyclic group with the absolute numerical
threshold: a bounded function with a large cube correlates with a test
read on the integer representatives. This is a tool for the fixed family
of the simultaneous comparison. It is not that family. -/
theorem cyclic_inverse_abs (hD : (10:ℝ)^600 ≤ D) (hb : 100 ≤ b) (hd : (D:ℝ) ≤ b)
    (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b) (hw : ∀ y, |W y| ≤ 1)
    (hc : exp (-(b^40)) ≤ (dual J).cube (fun y => (W y:ℂ))) :
    ∃ (m : ℕ) (F : Test m 1) (g : Orbit J.n m 1), Data F (4*b^185) ∧
      exp (-(b^172)) ≤ |av fun y => W y * g.test F (read J y)| :=
  cyclic_inverse (DA.Model.small_doubling hD) hb hd hn hi hw hc

end DX
end FourTerm
