module

public import FourTermBound.DVClassifiedData

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL
open Grid Smoothing Local FiberSum.Cover DN.LiftLaw
attribute [local irreducible] K E B P T rank
variable {χ : Type} {p C d r k o a l : ℕ} {w t δ : ℝ} {I : Box}
  {f : Pt I.n → ℝ} {U : Fiber I d} {W : Kernel d}


namespace Classified
variable (R : Classified p w U.W r k o a l) (call : Call p C δ w t I f U)
local notation "v" => chartWidth (B p) w
open DT

open DN
local notation "A" => R.chart call
local notation "XX" => Classes k o a l


theorem rows : (R.data call).Rows := by
  constructor
  · exact R.base.bound.normal
  intro i
  have he := (R.base.normal call i).size
  change _ ≤ (R.data call).digitScale i * _
  rw [R.digit_scale call (i:XX)]
  exact he

theorem columns : (R.data call).Columns := by
  refine ⟨R.base.along,?_⟩
  intro i j
  change XX at i
  rcases i with i|i|i
  · exact R.base.across (.inl i) ((Reduced.active call).trans (R.long i).le) j
  · change 0 * _ ≤ 2*v
    rw [zero_mul]
    exact mul_nonneg (by norm_num) R.base.pos.le
  change scale A i * |R.base.code.extra (basisVector (.inr (.inr i))) j| ≤ 2*v
  rw [R.scale_eq call (i:Fin a ⊕ Fin l)]
  exact R.base.across _ (R.usable i).1 j

theorem aligned : (R.data call).Aligned := by
  intro i z
  change mat R.row z (i.natAdd r) =
    DN.coordinate v (R.deck (i.natAdd r)) (R.base.σ (.inl i)) z
  rw [R.sheet_row,deck,Fin.append_right]

/-- The DN sampler and all of its mass and coordinate estimates
from one normalized DL basis, with the sheets in threshold order. -/
def atlas : Atlas p w U where
  reference := A
  r := r
  k := k
  law := R.presentation call
  geom := R.layout call
  data := R.data call
  columns := R.columns call
  rows := R.rows call
  aligned := R.aligned call
  clear := Products.fixed_clear p (r+k)
  upper := R.all_upper call
  lower := R.lower call

theorem rank_bound (y : Center U) :
    ((R.atlas call).tilt call y).prob (fun L => ¬ L.Good) ≤ exp (-((p:ℝ)^2)) :=
  (R.atlas call).rank_failure call y

theorem comparison (y : Center U) {b : ℝ} (hb : budget p w ≤ b) (hE : b^100 ≤ E p) :
    (((R.atlas call).densities call).lift y).Comparison call b :=
  (R.atlas call).comparison call y hb hE

end Classified
end DL
end FourTerm
