module

public import FourTermBound.DVInsertionCost
public import FourTermBound.DVInsertionPeriod

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ} {θ φ l u v : β → Vec m} {ok : (β → Pair d k) → Prop}

/-- Insertion data at the sampled points. The direction map is allowed
to vary, in particular by evaluation at short integer labels. -/
structure Coordinates (F : Test d k) (H : AddSubgroup (Vec k))
    (s : Finset β) (b B r : ℝ) (m : ℕ) where
  big : 100 ≤ b
  high : b ≤ B
  floor : exp (-(12*B/2)) ≤ r
  dim : (m:ℝ) ≤ 12*B
  data : Data F b
  q : ℕ
  positive : 0 < q
  e : β → Pair d k
  g : β → Pair d k
  U : β → Pt d
  V : β → Pt k
  direction : β → Insertion F.G H m
  small : ∀ i ∈ s, Bounded (e i).1 (exp B)
  size : ∀ i ∈ s, (direction i).Size B
  periods : ∀ i ∈ s, (direction i).Integral q
  commute : ∀ i ∈ s, (direction i).Compatible (g i)

namespace Coordinates
variable (W : Coordinates F H s b B r m)

def right (i : β) := DQ.pair W.q (W.U i) (W.V i)

def test : Inserted F H s r m where
  cost := 12*B
  large := by linarith only [W.high,W.big]
  room := W.floor
  size := W.dim
  formula i := (W.direction i).place (W.e i) (W.g i) (W.right i)
  period i hi := (W.direction i).periodic_read W.positive (W.periods i hi) _ _ _ _
  motion i hi z w ε := (W.direction i).lipschitz W.big W.data W.high (W.size i hi)
    _ _ _ (W.small i hi) (W.commute i hi) z w (ε:=ε)

def reassemble (l u v : β → Vec m) (c : Vec m) (i : β) : Pair d k :=
  let J := (W.direction i).J
  F.G.prod (F.G.prod (W.e i) (J (l i+c)))
    (F.G.prod (F.G.prod (W.g i) (J (u i))) (F.G.prod (J (v i)) (W.right i)))

lemma reduce (i : β) (hi : i ∈ s) (w : Vec m) (p : Pt m) :
    equivalent F H (W.test.formula i (w+asReal p)) (W.test.formula i w) :=
  (W.direction i).periodic W.positive (W.periods i hi) _ _ _ _ _ _

lemma assemble (i : β) (hi : i ∈ s) (l u v : β → Vec m) (c : Vec m) :
    equivalent F H (W.test.formula i (l i+u i+v i+c)) (W.reassemble l u v c i) := by
  rw [show l i+u i+v i+c = l i+c+u i+v i by abel]
  exact ((W.direction i).reorder _ _ (W.commute i hi) _ _ _).agrees _

end Coordinates

end Signal
end FourTerm
