module

public import FourTermBound.DVSimpleInputs
public import FourTermBound.DVCMean

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {V : Progressions m} {P : DI.Sample.Path n m} {f : Pt n → ℂ} {a : Pt m → ℝ}

def probe (V : Progressions m) (f : Pt n → ℂ) (P : DI.Sample.Path n m) (a : Pt m → ℝ) :=
  cavg V.support fun y => f (site P y) * wave (a y)

structure Series (n : ℕ) where
  freq : Finset (Vec n)
  coef : Vec n → ℂ

namespace Series
variable (T : Series n)

def approx (x : Pt n) := ∑ ξ ∈ T.freq, T.coef ξ * wave (form 0 ξ x)

def Small (L : ℝ) :=
  (T.freq.card:ℝ) + ∑ ξ ∈ T.freq, ‖T.coef ξ‖ ≤ exp L

def Covers (V : Progressions m) (f : Pt n → ℂ) (P : DI.Sample.Path n m) (r : ℝ) :=
  ∀ a : Pt m → ℝ, Affine a → ‖probe V (f - T.approx) P a‖ ≤ r

def Tracks (R : Rule (DI.Sample.Path n m)) (V : Progressions m) (f : Pt n → ℂ) (r : ℝ) :=
  ∃ e : DI.Sample.Path n m → ℝ, (∀ P ∈ R.nodes, T.Covers V f P (e P)) ∧ R.apply e ≤ exp (-r)

end Series

def BoundedInput (I : Box) (f : Pt I.n → ℂ) :=
  (∀ x, ‖f x‖ ≤ 1) ∧ ∀ x, x ∉ I.sites → f x = 0

/-- DGsample (1) for the linear tests on the unrestricted sampler of DH.
The parameter of DGsample here is b^10000. Constants are absorbed into
the complex coefficients of the ambient phases. -/
def Linear (D : ℕ) : Prop :=
  ∀ (I J : Box) (N : ℕ) (U : Fin I.n → ℕ) (b : ℝ),
    0 < I.n → (D:ℝ) ≤ b → Ranges I J N U b →
    ∀ (V : Progressions J.n), DI.Slice (b^9300) J V →
    ∀ f, BoundedInput I f →
      ∃ T : Series I.n, T.Small (b^180000) ∧ T.Tracks (rule I J.n U) V f (b^10000)

end DG
end FourTerm
