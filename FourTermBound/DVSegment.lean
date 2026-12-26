module

public import FourTermBound.DVBandPlane
public import FourTermBound.DVBandDensity
public import FourTermBound.DVDNDrawn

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

/-- Slice together with the two elementary step conditions needed
by DR for normalized real intervals and modular labels. -/
structure Segment (A : Chart p w U) (b : ℝ) where
  V : Progressions A.total
  fits : DI.Slice b A.box V
  room : B p ≤ b
  small : (V.step:ℝ) ≤ T p
  divides : V.step ∣ cover p w

namespace Segment
variable (J : Segment A b) (R : Drawn A)

def from_slice (call : Call p C δ w t I f U) (hb : B p ≤ b)
    (hM : exp b ≤ (modulusLimit (budget p w):ℝ))
    {V : Progressions A.total} (hv : DI.Slice b A.box V) : Segment A b where
  V := V
  fits := hv
  room := hb
  small := (hv.step.trans hM).trans
    (Nat.cast_le.mpr ((Nat.le_self_pow (by decide : (8:ℕ) ≠ 0) _).trans call.late.upper))
  divides := cover_dvd V.positive (Nat.cast_le (α:=ℝ) |>.mp (hv.step.trans hM))

def source (Z : Window A) : Segment A (B p) where
  V := Z.V
  fits := Z.fits
  room := le_rfl
  small := (Z.intervals.piv.step_le A.big)
  divides := step_dvd Z

def primary : Band b I.n := Band.atSlice J.fits A.first A.first_side J.small
def extra : Band b 32 := Band.atSlice J.fits A.extra A.extra_side J.small
def paired : Band b (rest p A.a) := Band.atSlice J.fits A.paired A.paired_side J.small
def plane : Plane I.n := R.R.frame.onBands J.primary J.extra
def pairs := R.D.onBand J.paired A.big J.room

def raw : DQ.System I.n A.small.n A.large.n A.a 0 0 where
  m := A.longs
  M := cover p w
  h := J.V.step
  positive := cover_pos _ _
  step := J.V.positive
  divides := J.divides
  base i := J.V.base (Fin.castAdd A.actual i)
  L := R.R.line
  P := R.P
  X i := Fin.elim0 i
  Z i := Fin.elim0 i

theorem good (hg : R.Good) : (J.raw R).Good (rank p) := hg

lemma primary_at (Z : Window A) (s : Vec I.n) :
    (source Z).primary.param s = Z.intervals.piv.param s := rfl
lemma extra_at (Z : Window A) (s : Vec 32) :
    (source Z).extra.param s = Z.intervals.extra.param s := rfl
lemma paired_at (Z : Window A) (s : Vec (rest p A.a)) :
    (source Z).paired.param s = Z.intervals.other.param s := rfl

lemma same_plane (Z : Window A) :
    (source Z).plane R = (R.model Z).plane Z.intervals := rfl
lemma same_pairs (Z : Window A) :
    (source Z).pairs R = (R.model Z).D.normalize Z.intervals.other A.big := rfl

lemma same_modular (Z : Window A) (L : Right Z) (h : R.Good)
    (x : Pt I.n) (o : Pt A.a) (u : Pt A.small.n) (v : Pt A.large.n) :
    ((source Z).raw R).load x o u v = (R.modular Z L h).D.load x o u v := rfl

end Segment
end DN
end FourTerm
