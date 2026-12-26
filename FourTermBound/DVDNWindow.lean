module

public import FourTermBound.DVDNParameterBox
public import FourTermBound.DVDNRestrict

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

/-- A group test and an original physical slice from DN §5. -/
structure Window (A : Chart p w U) where
  item : DI.Item
  data : Data item.F (B p)
  V : Progressions A.total
  fits : DI.Slice (B p) A.box V

namespace Window
variable {A : Chart p w U} (Z : Window A)

def setup : Setup p w U Z.item.d Z.item.k where
  b := A.b
  μ := A.μ
  a := A.large.a
  n := A.large.n
  h := A.small.a
  s := A.small.n
  R := A.large.R
  V := restrict Z.V (fun j => Fin.natAdd A.longs (Fin.castAdd A.small.n j))
  N := A.large.N
  L := A.small.R
  J := restrict Z.V (fun j => Fin.natAdd A.longs (Fin.natAdd A.large.n j))
  M := A.small.N
  F := Z.item.F
  H := A.large.H
  e := A.large.e
  A := A.small.H
  e' := A.small.e
  count := A.count
  big := actualPart Z.fits A.large _ A.sides_large
  above := A.above
  small := actualPart Z.fits A.small _ A.sides_small
  below := A.below
  step := rfl
  data := Z.data
  coord := A.large.coord
  lip := A.large.lip
  coord' := A.small.coord
  lip' := A.small.lip
  mass := A.mass
  upper := A.upper

def outputs : Outputs Z.setup where
  a := A.a
  o := A.o
  dims := A.dims
  E := A.row
  H := A.deck
  O := A.O
  e := A.e
  N := A.N
  norm := A.norm
  small := A.omitted
  loc := A.loc
  lip := A.lip

def axes : DL.Axes Z.outputs where
  col := A.col
  small := A.bounded
  inverse := A.inverse
  lifts := A.lifts

def group (e : Fin m → Fin A.longs) : LongSlice p Z.V.step m :=
  longPart Z.fits (fun i => Fin.castAdd A.actual (e i)) (fun i => A.sides_long (e i))

def intervals : DS.Long Z.outputs where
  piv := Z.group (fun i => Fin.castAdd (DS.rest p A.a) (Fin.castAdd 32 i))
  extra := Z.group (fun i => Fin.castAdd (DS.rest p A.a) (Fin.natAdd I.n i))
  other := Z.group (fun i => Fin.natAdd (I.n+32) i)

end Window
end DN
end FourTerm
