module

public import FourTermBound.DVXPathFreeze
public import FourTermBound.DVTrackedAtlas
public import FourTermBound.DVTrackedOutput

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX
open DN DN.LiftLaw Cubes Cubes.Count FiberSum FiberSum.Split Matrix
open DL DL.Code FiberSum.Split.Whole

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- Every sample of the actual sampling rule of the atlas has `PathData`:
this is DN (5), the integral lift of the heights along the path. -/
theorem path_data_atlas {R : Drawn ((S.actualDensities call).atlas y)}
    (hr : R ∈ (S.draw call y).nodes) :
    PathData ((S.actualDensities call).atlas y) R := by
  refine ⟨nearestAt ((S.actualDensities call).atlas y)
      (((S.actualDensities call).atlas y).coefficients call R.R.inputs),
    errorAt ((S.actualDensities call).atlas y)
      (((S.actualDensities call).atlas y).coefficients call R.R.inputs),
    fun z hz k => ?_⟩
  obtain ⟨h1,h2,h3⟩ := (S.dataAt call y).path_poly call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) hr hz k
  refine ⟨?_,?_,h3⟩
  · exact h1.trans (readZ_at _ _ _)
  · exact h2.trans (readR_at _ _ _)

end atlas

end DX
end FourTerm
