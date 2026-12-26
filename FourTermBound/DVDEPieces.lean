module

public import FourTermBound.DVDEOffset

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Pt I.n → Vec d} {Z : Pt I.n → ℝ}

variable {g : Orbit I.n d k}

/-- A representation of one scalar projection, now valid in the earlier coordinates.
Only the bounds on its slow terms use the side lengths of the recorded box. -/
structure Pieces (I : Box) (G : Law d 1) (X : Pt I.n → Vec d) (Z : Pt I.n → ℝ)
    (L : ℝ) where
  S : Finset (Pt d)
  low : ∀ j ∈ S, smallRow j (exp L)
  iso : ∀ x y, x ∈ Signal.nullspace S → y ∈ Signal.nullspace S → G.cross x y 0 = 0
  s : Vec d
  small : Bounded s 1
  E : Line I.n d
  K : Line I.n d
  A : Pt I.n → Vec d
  es : Slow I L E
  fits : ∀ x, K x ∈ Signal.nullspace S
  z : Pt I.n → Vec 1
  t : Pt I.n → Vec 1
  zs : Slow I L z
  zp : Pure z
  D : ℕ
  pos : 0 < D
  price : (D:ℝ) ≤ exp (L+L)
  ar : Fractions D A
  tr : Fractions D t
  c : Pt I.n → ℝ
  aff : Affine c
  horiz : ∀ y, X y = E y+s+K y+A y
  vert : ∀ y, Z y = c y + z y 0 + t y 0 + correction G (E y+s) (K y) (A y) 0

lemma pieces (hz : Quadratic Z) (C : DD.Output I G (direction g) Z L) :
    Nonempty (Pieces I G g.X Z L) := by
  obtain ⟨p,hp⟩ := reduced_base (g.X 0)
  let s := g.X 0-asReal p
  let K := direction g-C.E-C.A
  have ha := C.ar.add (integral_price p)
  rw [add_zero] at ha
  obtain ⟨D,hd,hD,hA,ht⟩ := ha.together C.tr
  refine ⟨⟨C.R,C.low,C.iso,s,hp,C.E,K,fun y => C.A y+asReal p,C.es,
    C.fits,C.z,C.t,C.zs,C.zp,D,hd,hD,hA,ht,_,
    (high.remainder hz).sub (translate_cost G s (asReal p) C.E K C.A),?_,?_⟩⟩
  · intro y
    change g.X y = C.E y+(g.X 0-asReal p)+(g.X y-g.X 0-C.E y-C.A y)+(C.A y+asReal p)
    abel
  intro y
  have he : high Z y - correction G (C.E y) (K y) (C.A y) 0 = C.z y 0 + C.t y 0 :=
    C.equation _
  linarith only [he]

end DE
end FourTerm
