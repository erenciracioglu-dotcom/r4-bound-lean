module

public import FourTermBound.DVSlideCenter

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
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

open Parts
variable (Z : Window A) (L : Right Z) (hg : R.Good) (G : Factors Z.outputs)
  (a₁ : Pt I.n → ℝ) (N : Finset (Pt I.n → ℝ)) {M : ℕ}

open Menu DQ

variable (Y : Finset (SiteMaps Z)) {H : ℝ}
  (z z' : Mark A)



open Signal


def evalPoint (y : Pt A.total) : Signal.Pair Z.item.d Z.item.k :=
  let m := Mark.atSample A y
  Z.item.F.G.prod (Z.item.F.G.prod (leftAt Z G m) (middleMap Z G m (R.R.site y)))
    (DQ.pair L.q (numerator R Z L m) (centralNum R Z L m))

def moveCenter (v : Vec Z.item.k) : Factors Z.outputs :=
  ⟨raised G.left v,G.middle⟩

lemma move_left (v : Vec Z.item.k) (m : Mark A) :
    leftAt Z (moveCenter Z G v) m = Signal.raise (leftAt Z G m) v :=
  raised_eval G.left v _

lemma move_mid (v : Vec Z.item.k) (m : Mark A) :
    middleMap Z (moveCenter Z G v) m = middleMap Z G m := rfl

lemma move_read (v : Vec Z.item.k) (y : Pt A.total) :
    signedAt R Z L hg (moveCenter Z G v) a₁ y =
      a₁ (R.R.site y) * Z.item.F.F (evalPoint R Z L G y).1 ((evalPoint R Z L G y).2+v) := by
  rw [signedAt,factor_read,move_left,move_mid,Response,raised_prod,raised_prod]
  rfl

structure RawBounds (Z : Window A) (L : Right Z) (G : Factors Z.outputs)
    (Y : Finset (SiteMaps Z)) : Prop where
  denom : (L.q:ℝ) ≤ exp (Menu.cost p w)
  values : ∀ y ∈ Z.V.support,
    let v := leftAt Z G (Mark.atSample A y)
    Bounded v.1 (exp (Menu.cost p w)/4) ∧ Bounded v.2 (exp (Menu.cost p w)/4)
  middle : ∀ y ∈ Z.V.support, middleMap Z G (Mark.atSample A y) ∈ Y

variable {Z L G Y}

lemma RawBounds.fit (h : RawBounds Z L G Y) {v : Vec Z.item.k} (hv : Bounded v 1) :
    SampleFits Z L (moveCenter Z G v) Y := by
  have ht : 100 ≤ Menu.cost p w := by
    apply le_trans _ (final_cost A.big w).high
    exact A.big.trans (le_self_pow₀ (by linarith only [A.big]) (by decide))
  refine ⟨h.denom,fun y hy => ?_,h.middle⟩
  dsimp only
  rw [move_left]
  exact raise_cap ht _ (h.values y hy).1 (h.values y hy).2 hv

end Segment
end DN
end FourTerm
