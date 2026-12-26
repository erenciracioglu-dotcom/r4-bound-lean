module

public import FourTermBound.DVModularTrim
public import FourTermBound.DVScalarCap
public import FourTermBound.DVWallPrice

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


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

/-- A spatial ramp and a single modular quadrature valid simultaneously
for all targets and actual labels. The precision z is independent of b. -/
structure Smooth (J : Segment A b) (R : Drawn A) (z : ℝ) where
  low : b ≤ z
  ramp : Ramp I.n z
  close : avg I.sites (fun i => |(J.plane R).density (normalized I i) -
    (J.plane R).jac * ramp.val (normalized I i)|) ≤ (J.plane R).jac * exp (-(z^29))
  table : DQ.Trimmed (J.raw R) b z

include call hg in
theorem smooth_exists (hz : b ≤ z) (he : z ≤ E p) : Nonempty (J.Smooth R z) := by
  have hl := A.big.trans J.room
  have hu := hl.trans hz
  have hd := call.dimension.trans (J.room.trans hz)
  have hp := (J.safe R call).raise (by linarith only [hl]) hz
  obtain ⟨H⟩ := DQ.System.plan (J.suitable R call hg) A.big J.room
  refine ⟨hz,⟨hp.soft hu hd,hp.soft_cap hu hd,hp.soft_lip hu hd⟩,
    DS.Plane.AtBudget.soft_close (I:=I) hp hu hd ?_,H.trim hl hz⟩
  intro j
  rw [← le_log_iff_exp_le (by exact_mod_cast I.pos j)]
  have ht : E p ≤ P p :=
    (le_self_pow₀ (by linarith only [hu,he] : 1 ≤ E p) (by decide : (2:ℕ) ≠ 0)).trans
      call.late.size.1
  exact (pow_le_pow_left₀ (by linarith only [hu]) (he.trans ht) 30).trans (call.log_side j).le

end Segment
end DN
end FourTerm
