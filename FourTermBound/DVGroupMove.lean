module

public import FourTermBound.DVModuloCenter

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

lemma cross_reverse (G : Law d k) (x y : Vec d) :
    G.cross x y = -G.cross y x := by
  funext i
  have he := G.alternating (x+y) i
  simp only [Pi.add_apply,mul_add,add_mul,sum_add_distrib,G.alternating] at he
  simp only [Law.cross,Pi.neg_apply]
  linarith only [he]

lemma commute (h : G.cross x.1 y.1 ∈ H) :
    ModCenter H (G.prod x y) (G.prod y x) := by
  simp only [ModCenter,Law.prod,add_comm y.1 x.1,add_comm y.2 x.2,add_sub_add_left_eq_sub,
    true_and]
  exact H.sub_mem (by rw [cross_reverse]; exact H.neg_mem h) h

def conjugate (G : Law d k) (x y : Pair d k) : Pair d k :=
  (y.1,y.2+G.cross x.1 y.1-G.cross y.1 x.1)

lemma conjugate_move (G : Law d k) (x y : Pair d k) :
    G.prod x y = G.prod (conjugate G x y) x := by
  simp only [Law.prod,conjugate,Prod.mk.injEq]
  constructor <;> abel

open DQ
lemma through_right (G : Law d k) (hq : 0 < q) (p : Pt d) (t : Pt k) (u : Pt d) (v : Pt k) :
    G.prod (asReal (times q p),asReal t) (DQ.pair q u v) =
      G.prod (DQ.pair q u v) (asReal (times q p),asReal (t - intCross G u p - intCross G u p)) := by
  simp only [Law.prod,DQ.pair,Prod.mk.injEq,add_comm (frac q u) _,true_and]
  rw [cross_reverse G (asReal _),rational_cross G hq]
  ext i
  simp only [Pi.add_apply,Pi.neg_apply,Pi.sub_apply,asReal,Int.cast_sub]
  ring

lemma pass_right (F : Test d k) (hq : 0 < q) (p : Pt d) (t : Pt k) (u : Pt d) (v : Pt k)
    (g : Pair d k) :
    equivalent F H (F.G.prod g (DQ.pair q u v))
      (F.G.prod g (F.G.prod (asReal (times q p),asReal t) (DQ.pair q u v))) := by
  rw [through_right F.G hq,← Law.assoc]
  exact equivalent.right_lattice F _ _ _

end Signal
end FourTerm
