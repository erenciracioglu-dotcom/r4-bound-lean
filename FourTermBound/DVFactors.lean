module

public import FourTermBound.DVSetup

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing

namespace Joint
variable {j n d k : ℕ} (G : Joint j n d k)

def point (i : Pt j) (v : Pt n) := (G.X i + G.Y v,G.Z i v)

def prod (L : Law d k) (H : Joint j n d k) : Joint j n d k where
  X i := G.X i + H.X i
  Y v := G.Y v + H.Y v
  Z i v := G.Z i v + H.Z i v + L.cross (G.X i+G.Y v) (H.X i+H.Y v)
  horiz a := (G.horiz a).add (H.horiz a)
  horiz' a := (G.horiz' a).add (H.horiz' a)
  central a := ((G.central a).add (H.central a)).add
    (Mixed.bilinear L G.horiz H.horiz G.horiz' H.horiz' a)

lemma prod_point (L : Law d k) (H : Joint j n d k) (i : Pt j) (v : Pt n) :
    (G.prod L H).point i v = L.prod (G.point i v) (H.point i v) := by
  simp only [point,prod,Law.prod]
  exact Prod.ext (add_add_add_comm _ _ _ _) rfl

def shift (f : Pt j → Pt n → Vec k) (h : ∀ a, Mixed (fun i v => f i v a)) : Joint j n d k where
  X := G.X
  Y := G.Y
  Z i v := G.Z i v + f i v
  horiz := G.horiz
  horiz' := G.horiz'
  central a := (G.central a).add (h a)

end Joint

namespace DT
variable {a d j k n : ℕ}

def move (g : Vec d × Vec k) (u : Vec k) : Vec d × Vec k := (g.1,g.2 + u)

lemma move_left (L : Law d k) (x y : Vec d × Vec k) (u : Vec k) :
    L.prod (move x u) y = move (L.prod x y) u := by
  simp only [Law.prod,move,Prod.mk.injEq,true_and]
  abel

lemma move_right (L : Law d k) (x y : Vec d × Vec k) (u : Vec k) :
    L.prod x (move y u) = move (L.prod x y) u := by
  simp only [Law.prod,move,Prod.mk.injEq,true_and]
  abel

lemma three_prod (L : Law d k) (x y z : Vec d × Vec k) (u v : Vec k) :
    L.prod (L.prod (move x u) y) (move z v) =
      move (L.prod (L.prod x y) z) (u+v) := by
  rw [move_left,move_left,move_right]
  simp only [move,Prod.mk.injEq,true_and]
  abel

def mat (A : Fin k → Vec a) (x : Vec a) : Vec k := fun r => ∑ i, A r i * x i

lemma mat_sub (A : Fin k → Vec a) (x y : Vec a) : mat A (x-y) = mat A x - mat A y := by
  ext r
  simp only [mat,Pi.sub_apply,mul_sub,sum_sub_distrib]

lemma mat_pull (A : Fin k → Vec a) (B : Fin a → Vec d) (x : Vec d) :
    mat A (mat B x) = mat (fun r i => ∑ l, A r l * B l i) x := by
  ext r
  simp only [mat,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

lemma mat_int (A : Fin k → Vec a) (x : Pt a) : mat A (asReal x) = action A x := rfl

lemma mat_mixed (A : Fin k → Vec a) {x : Pt j → Pt n → Vec a}
    (h : ∀ r, Mixed fun i u => x i u r) (r : Fin k) :
    Mixed (fun i u => mat A (x i u) r) :=
  Mixed.sum _ _ fun l => (h l).scale _

lemma mat_quad (A : Fin k → Vec a) {x : Pt j → Vec a}
    (h : ∀ r, Quadratic fun i => x i r) (r : Fin k) :
    Quadratic (fun i => mat A (x i) r) :=
  Quadratic.sum _ _ fun l => (h l).mul_left _

end DT
end FourTerm
