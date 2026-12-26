module

public import FourTermBound.DVDNCommonBox
public import FourTermBound.DVExpectedRatio
public import FourTermBound.DVCenterFamily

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
open MeasureTheory

lemma Common.profile (U : Fiber I d) {J J' : Box} (e : J = J') {Φ : Potential U J}
    (h : DM.Profile Φ 2 b) : DM.Profile (move U e Φ) 2 b := by
  subst J'
  exact h

/-- The same parameter box is used at every center. The integral
hypotheses are all on the real coefficient space, independently
of the spatial integer draws and the DI tests. -/
structure Densities (p : ℕ) (w : ℝ) {I : Box} {d : ℕ} (U : Fiber I d) where
  ν : Measure (Center U)
  prob : IsProbabilityMeasure ν
  reference : Chart p w U
  atlas : Center U → Chart p w U
  at_center : ∀ y, (atlas y).b = y.val
  common : ∀ y, (atlas y).box = reference.box
  lift : ∀ y, LiftLaw (atlas y)
  average : reference.Coeff → ℝ
  integral : ∀ X, Expected ν (fun y => Common.move U (common y) (lift y).density X) (average X)
  constant : DM.independentOfRoot none average
  mass : DM.ShiftMean average 1

namespace Densities
variable (F : Densities p w U) (call : Call p C δ w t I f U)

def family : Family p w U where
  ν := F.ν
  prob := F.prob
  reference := F.reference
  atlas := F.atlas
  at_center := F.at_center
  law y := (F.lift y).law call

theorem regular : DM.Profile F.average 2 (P p^6) := by
  let _ := F.prob
  exact DM.profile_mean F.integral fun y => Common.profile U (F.common y) (F.lift y).regular

def raw (g : Pt I.n → ℝ) :=
  (F.reference.prior call).apply fun u =>
    avg F.reference.box.sites (g ∘ F.reference.place u) *
      F.average (F.reference.coefficients call u)

theorem mass_integrable : Integrable (fun y => (F.lift y).normalizer call) F.ν := by
  have hx := Expected.rule (F.reference.prior call)
    (fun u _ => F.integral (F.reference.coefficients call u))
  have eq (y) := (F.lift y).common_normalizer call F.reference (F.common y)
  simpa only [eq] using hx.finite

theorem weighted_mean (g : Pt I.n → ℝ) :
    Expected F.ν (fun y => (F.family call).eval g y * (F.lift y).normalizer call) (F.raw call g) := by
  have hx := Expected.rule (F.reference.prior call) (fun u _ =>
    (F.integral (F.reference.coefficients call u)).mul
      (avg F.reference.box.sites (g ∘ F.reference.place u)))
  have eq (y) := (F.lift y).common_mean call F.reference (F.common y) g
  simp only [eq] at hx
  exact hx

end Densities
end DN
end FourTerm
