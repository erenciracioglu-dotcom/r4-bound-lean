module

public import FourTermBound.DVPartnerPlane
public import FourTermBound.DVPartnerResidual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

variable {f l p : ℕ} {L B : ℝ} {S₀ : DK.Frame k}
    {G : Law d k} {W : Law f k}



open Signal.Selection
variable {K₀ : Vec d →ₗ[ℝ] Vec d} {T : Vec f →ₗ[ℝ] Vec d} {M₀ : DK.Frame f}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k} {H₀ : AddSubgroup (Vec k)}


/-- Partner data chosen in DH §2 and the projected horizontal space of §3.
W includes the chosen integral central multipliers. No distinctness
condition is imposed on partners. -/
structure Cluster (n d k f : ℕ) where
  S : DK.Frame k
  M : DK.Frame f
  T : Vec f →ₗ[ℝ] Vec d
  K : Vec d →ₗ[ℝ] Vec d
  W : Law f k
  X : Line n f
  Z : Pt n → Vec k
  pure : Pure Z

namespace Cluster
variable (C : Cluster n d k f)

abbrev Valid (G : Law d k) (L : ℝ) :=
  Geometry L G C.W C.S C.M C.T C.K

def onSlope (P : DI.Sample.Path n m) := C.X.comp (motion P.1)

def via (T : Vec f →ₗ[ℝ] Vec d) (X : Line n f) : Line n d :=
  T.toAddMonoidHom.comp X

def complement (X E R : Line m f) : Line m f := X - E - R

def middle (T : Vec f →ₗ[ℝ] Vec d) (K₀ : Vec d →ₗ[ℝ] Vec d)
    (X E R : Line m f) (a : Line m d) (y : Pt m) : Twin d f :=
  let u := complement X E R y
  (T u + K₀ (a y),u)

/-- Common splitting of the horizontal blocks and the simultaneous
central residual equations, with the partner variables still local. -/
structure Common (G : Law d k) (H₀ : AddSubgroup (Vec k)) (J : Box)
    (L : ℝ) (P : DI.Sample.Path n J.n) (g₀ : Orbit J.n d k) where
  e : Line J.n d
  r₀ : Line J.n d
  a : Line J.n d
  E : Line J.n f
  R : Line J.n f
  es : Slow J L e
  Es : Slow J L E
  rr : RationalAt L r₀
  Rr : RationalAt L R
  z : Pt J.n → Vec k
  t : Pt J.n → Vec k
  zs : Slow J L z
  tr : RationalAt L t
  zp : Pure z
  tp : Pure t
  kernel : ∀ z, C.S.space.mem z → z ∈ H₀
  fast : ∀ y, C.M.space.mem (complement (C.onSlope P) E R y)
  hor : ∀ y, direction g₀ y = e y + (middle C.T C.K (C.onSlope P) E R a y).1 + r₀ y
  rows : ∀ y i, i ∉ C.S.free →
    (rowsMap C.S (principal g₀ y).2 + C.Z (motion P.1 y) -
      pairCorrection C.S G C.W (e y,E y) (middle C.T C.K (C.onSlope P) E R a y)
        (r₀ y,R y)) i = z y i + t y i

structure Division (M : DK.Frame f) (X : Line n f) where
  E : Line n f
  R : Line n f
  mem : ∀ x, M.space.mem (complement X E R x)

variable {C : Cluster n d k f} (D₀ : Division C.M C.X)

def center (C : Cluster n d k f) (D₀ : Division C.M C.X) (x : Pt n) :=
  correction C.W (D₀.E x) (complement C.X D₀.E D₀.R x) (D₀.R x) - C.Z x

lemma center_pure : Pure (C.center D₀) :=
  (Pure.correction C.W D₀.E (complement C.X D₀.E D₀.R) D₀.R).sub C.pure

end Cluster

end DH
end FourTerm
