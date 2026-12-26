module

public import FourTermBound.DVSignedCoordinate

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

variable (call : Call p C δ w t I f U)

namespace Sheets
variable {z : Vec d}

def place (R : Sheets p w U z) (hB : 100 ≤ B p) (call : Call p C δ w t I f U)
    (hd : ∀ i, ProjectionRow U (R.H i) (DJ.squares R.N i) (chartWidth (B p) w) (B p))
    (y : Center U) : Sheets p w U y.val where
  a := R.a
  n := R.n
  N := R.N
  H := R.H
  R := R.R
  e i := coordinate (chartWidth (B p) w) (R.H i) (DJ.squares R.N i)
  size := R.size
  limit := R.limit
  origin := R.origin
  coord x _ _ i := (hd i).coordinates call (chart_bounds hB call.width).1 i rfl rfl y x
  lip i := (hd i).lip (chart_bounds hB call.width).1
    (pow_pos ((exp_pos _).trans_le (R.size i)) _)
    (exp_monotone (pow_le_pow_right₀ (by linarith only [hB]) (by decide : 6 ≤ 250)))

end Sheets

namespace Chart
variable (A : Chart p w U)

def AllUpper : Prop :=
  ∀ y : Center U, avg I.sites (fun i => indicator
    (block (value (chartPolys U (idCut I) y.val) i) (chartWidth (B p) w))) ≤ A.μ*exp (B p^5)

structure Change : Prop where
  upper : A.AllUpper
  left : ∀ i, ProjectionRow U (A.large.H i) (DJ.squares A.large.N i)
    (chartWidth (B p) w) (B p)
  right : ∀ i, ProjectionRow U (A.small.H i) (DJ.squares A.small.N i)
    (chartWidth (B p) w) (B p)
  missing : ∀ i, ProjectionRow U (A.O i) (A.N i) (chartWidth (B p) w) (B p)

def atCenter (call : Call p C δ w t I f U) (h : A.Change) (y : Center U) : Chart p w U where
  big := A.big
  b := y.val
  center := y.property
  μ := A.μ
  large := A.large.place A.big call h.left y
  small := A.small.place A.big call h.right y
  above := A.above
  below := A.below
  a := A.a
  o := A.o
  dims := A.dims
  row := A.row
  deck := A.deck
  O := A.O
  e i := coordinate (chartWidth (B p) w) (A.O i) (A.N i)
  N := A.N
  norm := A.norm
  omitted := A.omitted
  loc x _ _ i := (h.missing i).coordinates call (chart_bounds A.big call.width).1 i rfl rfl y x
  lip i := (h.missing i).lip (chart_bounds A.big call.width).1 (A.omitted i).1
    (exp_monotone (pow_le_pow_right₀ (by linarith only [A.big]) (by decide : 6 ≤ 10)))
  col := A.col
  bounded := A.bounded
  inverse := A.inverse
  lifts := A.lifts
  mass := A.mass
  upper := h.upper y

lemma common_box (h : A.Change) (y : Center U) : (A.atCenter call h y).box = A.box := rfl

end Chart
end DN
end FourTerm
