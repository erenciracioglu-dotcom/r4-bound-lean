module

public import FourTermBound.DVInsertAffine
public import FourTermBound.DVDHOuterPair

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

variable {G : Law d k} {H₀ : AddSubgroup (Vec k)} {L B : ℝ}
  {K₀ : Vec d →ₗ[ℝ] Vec d}


open Smoothing
variable {g : Orbit n d k} {e r₀ g₀ : Orbit J.n d k}
  {P : DI.Sample.Path n J.n} {θ : Pt J.n → Vec d}

/-- Rational part including the common denominator and the congruences
of the integer polynomial numerators. -/
structure RationalPart (q : ℕ) (r₀ : Orbit m d k) where
  U : Pt m → Pt d
  V : Pt m → Pt k
  eval : ∀ y, pointAt r₀ y = DQ.pair q (U y) (V y)
  compat : ∀ l x y, Matches l x y → Matches l (U x) (U y) ∧ Matches l (V x) (V y)

/-- DH (6) in group coordinates. The horizontal part of the
identity is the last splitting in §4. The two alternating terms
in the central part are precisely the correction in that formula. -/
structure Top (F : Test d k) (H₀ : AddSubgroup (Vec k)) (J : Box)
    (L : ℝ) (g : Orbit n d k) (K₀ : Vec d →ₗ[ℝ] Vec d) (q : ℕ)
    (P : DI.Sample.Path n J.n) (g₀ : Orbit J.n d k) where
  e : Orbit J.n d k
  r₀ : Orbit J.n d k
  θ : Pt J.n → Vec d
  affine : Phase.Coordinates θ
  small : ∀ y ∈ J.sites, Phase.InRange (pointAt e y) L
  positive : 0 < q
  denom : (q:ℝ) ≤ exp L
  rat : RationalPart q r₀
  iso : ∀ u v, F.G.cross (K₀ u) (K₀ v) ∈ H₀
  commute : ∀ u x, F.G.cross (K₀ u) (g.X x) ∈ H₀
  relation : ∀ y, Signal.ModCenter H₀ (principal g₀ y)
    (F.G.prod (principal e y) (F.G.prod (fast g P K₀ θ y) (principal r₀ y)))

namespace Top
variable (T : Top F H₀ J L g K₀ q P g₀)
  (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hB : 8*L ≤ B)
  (hk : Param K₀ L) (x : Vec d) (hx : Bounded x 1)

include hf hl hB hx in
lemma ranges (y : Pt J.n) (hy : y ∈ J.sites) :
    Phase.InRange (F.G.prod (x,0) (pointAt T.e y)) B := by
  have hp : 0 ≤ L := by linarith only [hf.large,hl]
  have hx' : Phase.InRange (x,(0 : Vec k)) L :=
    ⟨fun i => (hx i).trans (one_le_exp hp),fun _ => by simp; positivity⟩
  have h := Phase.growth hf hl hB hx' (T.small y hy)
  have he : exp B/4 ≤ exp B := by linarith only [exp_pos B]
  exact ⟨fun i => (h.1 i).trans he,fun j => (h.2 j).trans he⟩

def coords (hb : 100 ≤ b) (hf : Data F b) (hl : b ≤ L) (hB : 8*L ≤ B)
    (hk : Param K₀ L) (x : Vec d) (hx : Bounded x 1) :
    Signal.Coordinates F H₀ J.sites b B (exp (-b)) (d+k) where
  big := hb
  high := by linarith only [hb,hl,hB]
  floor := by rw [exp_le_exp]; linarith only [hb,hl,hB]
  dim := by rw [Nat.cast_add]; linarith only [hb,hl,hB,hf.horiz,hf.central]
  data := hf
  q := q
  positive := T.positive
  e y := F.G.prod (x,0) (pointAt T.e y)
  g y := pointAt g (site P y)
  U := T.rat.U
  V := T.rat.V
  direction _ := inserted q T.iso
  small y hy := (T.ranges hf hl hB x hx y hy).1
  size _ _ := hk.bound (by linarith only [hb,hl]) T.denom (by linarith only [hb,hl,hB])
  periods _ _ := hk.periods
  commute _ _ := inserted.commutes _ (fun u => T.commute u _)

end Top

end DH
end FourTerm
