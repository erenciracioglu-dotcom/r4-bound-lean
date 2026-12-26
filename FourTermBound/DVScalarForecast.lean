module

public import FourTermBound.DVSegment
public import FourTermBound.DVSpatialDensity
public import FourTermBound.DVOutputSites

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

theorem safe (call : Call p C δ w t I f U) : Plane.AtBudget b (J.plane R) := by
  have hl := A.big.trans J.room
  exact ⟨R.R.frame.band_det _ _,R.R.frame.band_small _ _,
    fun i => (R.R.frame.band_row _ _ A.big J.room i).trans
      (exp_monotone (pow_le_pow_right₀ (by linarith only [hl]) (by decide))),
    R.R.frame.band_jac _ _ A.big J.room (call.dimension.trans J.room)⟩

def large := restrict J.V (fun j : Fin A.large.n =>
  Fin.natAdd A.longs (Fin.castAdd A.small.n j))

def smallPart := restrict J.V (fun j : Fin A.small.n =>
  Fin.natAdd A.longs (Fin.natAdd A.large.n j))

variable (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

def base (A : Chart p w U) (x : Pt I.n) :=
  if here A x ∧ linear A.O (LiftLaw.height A x) = 0 then
    massFactor A.N * cutoff (normalizedError A x) else 0

def price (A : Chart p w U) (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n) :=
  massFactor (DJ.squares A.small.N) *
    (if A.small.R.products u = linear A.small.H (LiftLaw.height A x) then
      massFactor (DJ.squares A.large.N) *
        (if A.large.R.products v = linear A.large.H (LiftLaw.height A x) then (1:ℝ) else 0)
      else 0)

def modularMass := (J.raw R).load x (linear A.deck (LiftLaw.height A x)) u v

def labelsAt := avg J.smallPart.support fun u => avg J.large.support fun v =>
  price A x u v * J.modularMass R x u v

def realMass := R.D.massAt J.paired h J.room (mat A.row (normalizedError A x))

def volumeAt := (J.plane R).density (normalized I x) * J.realMass R h x

/-- Scalar density against the uniform site measure, including 1 / μ.
The actual labels are ordered small then large in the DQ system. -/
def weight := base A x * J.volumeAt R h x * J.labelsAt R x / A.μ

theorem volume_cap (call : Call p C δ w t I f U) :
    |J.volumeAt R h x| ≤ exp (b^13)*exp (b^12) := by
  rw [volumeAt,abs_mul]
  exact mul_le_mul (((J.plane R).density_cap _).trans (J.safe R call).jac)
    (R.D.massAt_cap J.paired h J.room _) (abs_nonneg _) (exp_pos _).le

end Segment
end DN
end FourTerm
