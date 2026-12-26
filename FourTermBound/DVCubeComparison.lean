module

public import FourTermBound.DVDNCubeShift
public import FourTermBound.DVCubeAverage
public import FourTermBound.DVCubeResidue

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

namespace Chart
variable (A : Chart p w U)
variable {D j : ℕ} {X : Cubes.Data A.total j} {Ψ : A.Coeff → ℝ}

/-- DM comparison for the two-draw prior with a fully specified integral
over the real kernel. This leaves the calculation of that integral to DL/DO. -/
theorem prior_cube (call : Call p C δ w t I f U) (hD : 0 < D) (hd : (D:ℝ) ≤ exp (P p^6))
    (hΨ : DM.Profile Ψ D (P p^6)) (hj : j ≤ 3) (hx : Cubes.In X A.box.sites)
    (hi : Cubes.Full X) {Φ : A.Coeff → ℝ} (hm : DM.Cube.FiberMean (Cubes.hom X) Ψ Φ)
    (g : Cubes.Face j → Pt I.n → ℂ) (hg : ∀ s x, ‖g s x‖ ≤ 1) :
    ‖(A.prior call).capply (fun u => A.product X g u*Ψ (A.coefficients call u)) -
      (A.prior call).capply (fun u => A.product X g u*Φ (A.coefficients call u))‖ ≤
        exp (-(P p^12)) :=
  hm.transfer (A.prior call) (A.coefficients call) (A.product X g)
    (fun _ hz => A.cube_shift call hD hd hΨ hj hx hi hz g hg)

end Chart
end DN

end FourTerm
