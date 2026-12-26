module

public import FourTermBound.DVReadModular
public import FourTermBound.DVTrackedAtlas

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

variable {A : Chart p w U}

variable (call : Call p C δ w t I f U)

open MeasureTheory

namespace Atlas
variable (S : Atlas p w U) (y : Center U)


theorem observations :
    ∀ R ∈ (S.draw call y).nodes,
      ∀ z ∈ ((S.actualDensities call).atlas y).box.sites, LiftLaw.TracksAt R z :=
  fun _ hr _ hz => (S.dataAt call y).observations call (S.columnsAt call y)
    (S.rowsAt call y) (S.alignedAt call y) hr hz S.clear

end Atlas
end DN

end FourTerm
