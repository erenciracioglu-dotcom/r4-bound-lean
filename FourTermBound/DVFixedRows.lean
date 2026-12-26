module

public import FourTermBound.DVCenterSolve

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

open Signal.Selection DJ
variable {L B : ℝ} {H₀ : AddSubgroup (Vec k)} {S₀ : DK.Frame k}
  {K₀ : Vec d →ₗ[ℝ] Vec d} {Y : Pt n → Vec k} {X : Line n d}
  {P : DI.Sample.Path n J.n} {g₀ : Orbit J.n d k}


/-- Row identities after the horizontal partner decomposition has
been fixed. The free central rows carry no equations. -/
structure RowData (F : Test d k) (H₀ : AddSubgroup (Vec k)) (J : Box)
    (L : ℝ) (X : Line n d) (S₀ : DK.Frame k) (Y : Pt n → Vec k)
    (K₀ : Vec d →ₗ[ℝ] Vec d) (P : DI.Sample.Path n J.n) (g₀ : Orbit J.n d k) where
  e : Line J.n d
  r₀ : Line J.n d
  a : Line J.n d
  E : Pt J.n → Vec k
  R : Pt J.n → Vec k
  smooth : Pure E
  rational : Pure R
  bound : ∀ y ∈ J.sites, Bounded (e y) (exp L) ∧ Bounded (E y) (exp L)
  q : ℕ
  positive : 0 < q
  denom : (q:ℝ) ≤ exp L
  rx : Fractions q r₀
  rz : Fractions q R
  kernel : ∀ z, S₀.space.mem z → z ∈ H₀
  horiz : ∀ y, direction g₀ y = e y + remaining X P K₀ a y + r₀ y
  rows : ∀ y i, i ∉ S₀.free →
    rowValue (S₀.M i) ((principal g₀ y).2 -
      correction F.G (e y) (remaining X P K₀ a y) (r₀ y)) =
      E y i + Y (motion P.1 y) i + R y i

structure FixedRows (F : Test d k) (L : ℝ) (X : Line n d) (S₀ : DK.Frame k)
    (Y : Pt n → Vec k) (K₀ : Vec d →ₗ[ℝ] Vec d) : Prop where
  dim : (k:ℝ) ≤ L
  good : S₀.good L
  ambientZ : Pure Y
  param : Param K₀ L
  iso : ∀ u v, S₀.space.mem (F.G.cross (K₀ u) (K₀ v))
  commute : ∀ u x, S₀.space.mem (F.G.cross (K₀ u) (X x))

namespace RowData
variable (T : RowData F H₀ J L X S₀ Y K₀ P g₀) (C : FixedRows F L X S₀ Y K₀)

def left : Orbit J.n d k :=
  monoOrbit T.e _ (T.smooth.through (inverse S₀))

def right : Orbit J.n d k :=
  monoOrbit T.r₀ _ (T.rational.through (inverse S₀))

lemma ratio : Nonempty (RationalPart (denominator S₀*T.q) T.right) :=
  mono_rational _ (T.rx.extend (denominator_pos S₀) T.positive)
    (T.rz.lift T.positive S₀)

lemma relation (y : Pt J.n) :
    Signal.ModCenter H₀ (principal g₀ y)
      (F.G.prod (principal T.left y)
        (F.G.prod (fast (ambient X S₀ C.ambientZ) P K₀ T.a y) (principal T.right y))) := by
  simp only [left,right,triple,principal.mono,fast_ambient]
  exact ⟨T.horiz y,from_equations T.kernel (T.rows y)⟩

end RowData

end DH
end FourTerm
