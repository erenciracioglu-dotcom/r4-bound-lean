module

public import FourTermBound.DVPeriodizeMode
public import FourTermBound.DVSlowAt
public import FourTermBound.DVParameterSize

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

/-- The output of DD for an integral alternating form.
Represent the isotropic space by its annihilating rows. -/
structure Output (J : Box) (G : Law d 1) (X : Line J.n d)
    (Z : Pt J.n → ℝ) (L : ℝ) where
  R : Finset (Pt d)
  low : ∀ r ∈ R, smallRow r (exp L)
  iso : ∀ x y, x ∈ Signal.nullspace R → y ∈ Signal.nullspace R → G.cross x y 0 = 0
  E : Line J.n d
  A : Line J.n d
  es : Slow J L E
  ar : RationalAt L A
  fits : ∀ y, X y-E y-A y ∈ Signal.nullspace R
  z : Pt J.n → Vec 1
  t : Pt J.n → Vec 1
  zs : Slow J L z
  tr : RationalAt L t
  zp : Pure z
  tp : Pure t
  equation : ∀ y, high Z y - correction G (E y) (X y-E y-A y) (A y) 0 = z y 0 + t y 0

/-- The specialization of DD used in DH. The linear term
−ω(c,p) is included inside the periodized sum. -/
def Factorization (D : ℕ) : Prop :=
  ∀ (J : Box) (N : ℕ) (b : ℝ), 100 ≤ b → (D:ℝ) ≤ b →
    Sides J N → b^200000 ≤ log N →
    ∀ (d : ℕ) (G : Law d 1) (X : Line J.n d) (c : Vec d)
      (Z : Pt J.n → ℝ) (φ : Vec d → ℂ),
      (d:ℝ) ≤ b^290 → LowLaw G (b^292) → Quadratic Z → Amplitude φ (b^292) →
      exp (-(b^291)) ≤ ‖cavg J.sites (fun y => reading φ G (X y+c) (Z y))‖ →
      Nonempty (Output J G X Z (b^1500))

end DD
end FourTerm
