module

public import FourTermBound.DVHardSoft
public import FourTermBound.DVProbeMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}


/-- DR (2) after solving the spatial pivots and fixing the extra spatial
coordinates. The measure at an output includes its density. The left and
middle factors are joint orbits in the site and the retained labels. -/
structure RealSection (O : Outputs S) where
  walls : Walls I.n (B p)
  det : ℝ
  det_cap : 0 ≤ det ∧ det ≤ exp (B p^13)
  ℓ : ℕ
  law : Measure (Vec ℓ)
  prob : IsProbabilityMeasure law
  out : Vec ℓ → Vec O.a
  fiber : Vec O.a → Measure (Vec ℓ)
  finite : ∀ y, IsFiniteMeasure (fiber y)
  mass : ∀ y, (fiber y).real Set.univ ≤ exp (B p^12)
  left : Vec ℓ → Pt S.s → Joint I.n S.n m k
  middle : Pt S.s → Joint I.n S.n m k

namespace RealSection
variable (R : RealSection O) (M : Modular O)

def test (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m)
    (z : Vec R.ℓ) (b : Vec k) :=
  DQ.Response S.F (S.F.G.prod (move ((R.left z u).point i v) b)
    ((R.middle u).point i v)) M.q (M.D.horiz r u v) (M.D.central r u v)

lemma cap (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m)
    (z : Vec R.ℓ) (b : Vec k) : |R.test M i u v r z b| ≤ 1 :=
  (DQ.response_test S.F _ M.pos M.depth).1 _ _

def raw : Probe M := fun i u v r =>
  ∫ z, R.test M i u v r z 0 ∂(R.fiber (O.real i))

lemma raw_cap (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m) :
    |R.raw M i u v r| ≤ exp (B p^12) := by
  let _ := R.finite (O.real i)
  have h : ∀ᵐ z ∂R.fiber (O.real i), ‖R.test M i u v r z 0‖ ≤ 1 :=
    Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact R.cap _ _ _ _ _ _ _
  have hm := norm_integral_le_of_norm_le_const h
  rw [Real.norm_eq_abs,one_mul] at hm
  exact hm.trans (R.mass _)

def original : Probe M := fun i u v r =>
  R.det * (if R.walls.valid (normalized I i) then R.raw M i u v r else 0)

def adjusted (A : Fin k → Vec O.a) (z : Vec R.ℓ) : Probe M := fun i u v r =>
  ((radius (B p))⁻¹^O.a * shape (radius (B p)) (O.real i - R.out z)) *
    R.test M i u v r z (mat A (O.real i - R.out z))

def label (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (A : Fin k → Vec O.a) (z : Vec R.ℓ) : Label O where
  z := R.out z
  R := R.walls.ramp hx hn
  det := R.det
  det_cap := R.det_cap
  left := R.left z
  middle := R.middle
  A := A

lemma factor (hx : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p)
    (A : Fin k → Vec O.a) (z : Vec R.ℓ)
    (i : Pt I.n) (u : Pt S.s) (v : Pt S.n) (r : Pt M.D.m) :
    (R.label hx hn A z).fiber M i u v r =
      R.det * (R.walls.ramp hx hn).val (normalized I i) * R.adjusted M A z i u v r := by
  rw [Label.fiber,mul_assoc (_ * _)]
  rfl

end RealSection
end DT
end FourTerm
