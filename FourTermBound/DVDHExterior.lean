module

public import FourTermBound.DVDHMotion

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


open Stretch CX Smoothing
variable {V : Progressions J.n} {x : Fin J.n → ℕ} {z z' : Pt J.n}
  (hh : Budget b H r) (hv : DI.Slice b J V)

/-- An exterior pair on the sample variables. The right numerators need
only preserve congruences at the square of their common denominator. -/
structure Exterior (S : Progressions m) (H : ℝ) (d k : ℕ) where
  left : DS.Factor m d k
  q : ℕ
  u : Pt m → Pt d
  t : Pt m → Pt k
  pos : 0 < q
  bound : (q:ℝ) ≤ exp H
  values : ∀ y ∈ S.support, Bounded (left.eval (asReal y)).1 (exp H/4) ∧
    Bounded (left.eval (asReal y)).2 (exp H/4)
  respect : ∀ z z', Matches (q^2) z z' → Matches (q^2) (u z) (u z') ∧ Matches (q^2) (t z) (t z')
namespace Exterior
variable (Q : Exterior V H d k) {v : Vec k} (hw : Bounded v 1)
  (W : Plan V (Q.q^2) (pieces H))

def front (v : Vec k) (z : Pt J.n) :=
  ((Q.left.eval (asReal z)).1,(Q.left.eval (asReal z)).2+v)

def evaluate (F : Test d k) (z : Pt J.n) (g : Signal.Pair d k) :=
  F.G.prod (F.G.prod (Q.left.eval (asReal z)) g) (DQ.pair Q.q (Q.u z) (Q.t z))

def atPoint (F : Test d k) (v : Vec k) (z : Pt J.n) (g : Signal.Pair d k) :=
  Response F (F.G.prod (Q.front v z) g) Q.q (Q.u z) (Q.t z)

lemma shifted (F : Test d k) (v : Vec k) (z : Pt J.n) (g : Signal.Pair d k) :
    Q.atPoint F v z g = F.F (Q.evaluate F z g).1 ((Q.evaluate F z g).2+v) := by
  simp only [atPoint,Response,front,evaluate,Law.prod]
  congr 1
  abel

include hh hw in
lemma bounded (hz : z ∈ V.support) :
    Bounded (Q.front v z).1 (exp H) ∧ Bounded (Q.front v z).2 (exp H) := by
  refine ⟨fun i => ((Q.values z hz).1 i).trans (by linarith only [exp_pos H]), fun i => ?_⟩
  apply (abs_add_le _ _).trans
  linarith only [(Q.values z hz).2 i,hw i,hh.large,add_one_le_exp H]

include hh hv in
lemma varies (v : Vec k) (hx : x ∈ W.starts)
    (hz : z ∈ (W.piece x).support) (hz' : z' ∈ (W.piece x).support) :
    Bounded ((Q.front v z').1-(Q.front v z).1) (exp (-(20*H))) ∧
    Bounded ((Q.front v z').2-(Q.front v z).2) (exp (-(20*H))) := by
  simp only [front,add_sub_add_right_eq_sub]
  have he : exp H/4 ≤ exp H := by linarith only [exp_pos H]
  exact ⟨fun i => one_coordinate hh hv W hx hz hz' (Q.left.X i) fun y hy =>
      ((Q.values y hy).1 i).trans he,
    fun i => one_coordinate hh hv W hx hz hz' (Q.left.Z i) fun y hy =>
      ((Q.values y hy).2 i).trans he⟩

end Exterior

end DH
end FourTerm
