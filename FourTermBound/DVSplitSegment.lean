module

public import FourTermBound.DVSliceGroups
public import FourTermBound.DVIdealCoordinates
public import FourTermBound.DVScalarForecast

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

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace Segment
variable (J : Segment A b) (R : Drawn A)

open LiftLaw

lemma site_of_labels {s : Pt A.longs} {u : Pt A.small.n} {v : Pt A.large.n}
    (hs : s ∈ J.indices.support) (hu : u ∈ J.smallPart.support) (hv : v ∈ J.large.support) :
    paramSite A s u v ∈ A.box.sites :=
  J.fits.subset ((Groups.append_mem J.V s (Fin.append v u)).mpr
    ⟨hs,(Groups.append_mem (Groups.tail (n:=A.longs) (m:=A.actual) J.V) v u).mpr ⟨hv,hu⟩⟩)

theorem separate (g : Pt A.total → ℝ) :
    avg J.V.support g = avg J.smallPart.support fun u =>
      avg J.large.support fun v => avg J.indices.support fun s => g (paramSite A s u v) := by
  let W := Groups.tail (n:=A.longs) (m:=A.actual) J.V
  let F (s : Pt A.longs) (t : Pt A.actual) := g (Fin.append s t)
  have he : avg J.V.support g = avg W.support (fun t => avg J.indices.support fun s => F s t) :=
    (Groups.split (n:=A.longs) (m:=A.actual) J.V g).trans (avg.commute J.indices.support W.support F)
  refine he.trans ?_
  let K (t : Pt A.actual) := avg J.indices.support (fun s => F s t)
  exact (Groups.split (n:=A.large.n) (m:=A.small.n) W K).trans
    (avg.commute J.large.support J.smallPart.support (fun v u => K (Fin.append v u)))

end Segment
end DN
end FourTerm
