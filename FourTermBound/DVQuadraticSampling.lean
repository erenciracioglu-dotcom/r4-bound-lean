module

public import FourTermBound.DVSimpleInputs
public import FourTermBound.DVSignalPrecision

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}

/-- An ambient test with a single central coordinate, evaluated
also on sites beyond the original box. -/
structure Term (n : ℕ) where
  d : ℕ
  F : Test d 1
  g : Orbit n d 1

def Term.value (H : Term n) (x : Pt n) : ℂ := H.F.F (H.g.X x) (H.g.Z x)

structure QuadSeries (n : ℕ) where
  terms : Finset (Term n)
  coeff : Term n → ℂ

def probeAverage (J : Box) (f : Pt n → ℂ) (P : DI.Sample.Path n J.n) (a : Pt J.n → ℂ) :=
  cavg J.sites fun y => f (site P y) * a y

def realInput (w : Pt n → ℝ) (x : Pt n) : ℂ := w x

namespace QuadSeries
variable (T : QuadSeries n)

def approx (x : Pt n) := ∑ H ∈ T.terms, T.coeff H * H.value x

structure Small (L : ℝ) : Prop where
  size : (T.terms.card:ℝ) ≤ exp L
  mass : ∑ H ∈ T.terms, ‖T.coeff H‖ ≤ exp L
  data : ∀ H ∈ T.terms, Data H.F L

def Covers (J : Box) (w : Pt n → ℝ) (F : Test d k) (E : DJ.Expansion F (b^2))
    (P : DI.Sample.Path n J.n) (ε : ℝ) :=
  ∀ (g : Orbit J.n d k) (u : Pt k), u ∈ E.rows →
    ‖probeAverage J (realInput w-T.approx) P (DJ.modeValue g u (E.T u))‖ ≤ ε

def Tracks (J : Box) (R : Rule (DI.Sample.Path n J.n)) (w : Pt n → ℝ)
    (F : Test d k) (E : DJ.Expansion F (b^2)) (r : ℝ) :=
  ∃ e : DI.Sample.Path n J.n → ℝ, (∀ P ∈ R.nodes, 0 ≤ e P ∧ T.Covers J w F E P (e P)) ∧
    R.apply e ≤ exp (-r)

end QuadSeries

/-- The j=3 sampling input restricted to the probes needed in DH.
The discriminating family here is the central expansion of one fixed
test, with all sample orbits. The coefficient budget allows splitting
complex tests into real tests and absorbing constant terms. -/
def QuadraticSampling (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (w : Pt I.n → ℝ) (A : DI.Item), Input I w → Data A.F b →
    ∀ E : DJ.Expansion A.F (b^2), ∃ T : QuadSeries I.n,
      T.Small (b^289) ∧ T.Tracks J (rule I J.n U) w A.F E (b^16)

end DG
end FourTerm
