module

public import FourTermBound.DVScalarProbe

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


open LiftLaw
namespace Segment
variable (R : Drawn A) (Z : Window A) (L : Right Z) (hg : R.Good)
  (h : RealSize p A.a) (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

def oneValue (f : Pt I.n → ℝ) (e : Vec 32) :=
  DT.observe (R.modular Z L hg) f
    ((R.model Z).probe Z.intervals (R.modular Z L hg) A.big h
      (fun _ _ _ _ _ _ _ => 1) e) x u v

lemma one_expect (f : Pt I.n → ℝ) : Expected (cubeLaw 32)
    (oneValue R Z L hg h x u v f)
    ((base A x * (source Z).volumeAt R h x * f x) *
      (price A x u v * (source Z).modularMass R x u v)) := by
  let J := source Z
  let W := J.plane R
  let c := base A x * f x * price A x u v * J.modularMass R x u v * J.realMass R h x
  have he := Expected.mul c (W.density_spec (normalized I x))
  convert he using 1
  · funext e
    have hp := funext (one_probe R Z L hg h x u v e)
    change Z.setup.costAt (Z.outputs.site f) x u v *
      (R.modular Z L hg).D.filterMean x (Z.outputs.deck x) u v _ = _
    rw [hp,constant_label R Z L hg x u v]
    change (Z.outputs.site f x * Z.setup.weight x u v 1) * _ = _
    rw [base_eq,price_eq]
    unfold c W J
    ring
  · unfold c W J volumeAt
    ring

end Segment
end DN
end FourTerm
