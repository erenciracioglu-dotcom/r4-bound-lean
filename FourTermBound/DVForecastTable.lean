module

public import FourTermBound.DVForecastRamp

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
variable {J : Segment A b} {R : Drawn A} (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

variable {z : ℝ}

namespace Smooth
variable (S : J.Smooth R z)

def gate (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) :=
  S.table.Q.apply fun r =>
    (S.table.branch r).mask x (linear A.deck (LiftLaw.height A x)) u v

def labels (x : Pt I.n) := avg J.smallPart.support fun u => avg J.large.support fun v =>
  price A x u v * S.gate x u v

def spatial (y : Vec I.n) := (J.plane R).jac * S.ramp.val y

def value := base A x * (S.spatial (normalized I x) * J.realMass R h x) *
  S.labels x / A.μ

lemma spatial_le (y : Vec I.n) : |S.spatial y| ≤ (J.plane R).jac := by
  have hn := (J.plane R).jac_nn
  rw [spatial,abs_mul,abs_of_nonneg hn,abs_of_nonneg (S.ramp.cap _).1]
  exact mul_le_of_le_one_right hn (S.ramp.cap _).2

lemma gates : |J.modularMass R x u v - S.gate x u v| ≤ exp (-(z^24)) :=
  S.table.close _ _ _ _

include call in
lemma labels_close :
    |J.labelsAt R x - S.labels x| ≤ exp (b^3)*exp (b^3)*exp (-(z^24)) := by
  apply le_trans _ (mul_le_mul_of_nonneg_right (J.total_price call x) (exp_pos _).le)
  rw [labelsAt,labels,← avg.sub,← avg.mul_right]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro u _
  rw [← avg.sub,← avg.mul_right]
  apply (avg.abs_le_avg _ _).trans
  apply avg.mono
  intro v _
  have hn := price_nonneg x u v
  rw [← mul_sub,abs_mul,abs_of_nonneg hn]
  exact mul_le_mul_of_nonneg_left (S.gates x u v) hn

end Smooth
end Segment
end DN
end FourTerm
