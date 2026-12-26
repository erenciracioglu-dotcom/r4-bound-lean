module

public import FourTermBound.DVGroupMove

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

/-- A real linear family of group coordinates with all alternating
products in the invisible center. -/
structure Insertion (G : Law d k) (H : AddSubgroup (Vec k)) (m : ℕ) where
  J : Vec m →ₗ[ℝ] Pair d k
  isotropic : ∀ u v, G.cross (J u).1 (J v).1 ∈ H

namespace Insertion
variable (A : Insertion G H m)

def Compatible (g : Pair d k) := ∀ u, G.cross (A.J u).1 g.1 ∈ H

def Integral (q : ℕ) := ∀ p : Pt m, ∃ (x : Pt d) (z : Pt k),
    A.J (asReal p) = (asReal (DQ.times q x),asReal z)

def place (e g R : Pair d k) (u : Vec m) :=
  G.prod e (G.prod g (G.prod (A.J u) R))

lemma sum (u v : Vec m) : ModCenter H (A.J (u+v)) (G.prod (A.J u) (A.J v)) := by
  simp only [map_add,ModCenter,Prod.fst_add,Prod.snd_add,Law.prod,
    add_sub_cancel_left,true_and]
  exact A.isotropic u v

lemma split_right (e g R : Pair d k) (u v : Vec m) :
    ModCenter H (A.place e g R (u+v)) (A.place e g (G.prod (A.J v) R) u) := by
  unfold place
  rw [← Law.assoc G (A.J u)]
  exact ((A.sum u v).right G R).left G g |>.left G e

lemma split_left (e R : Pair d k) {g : Pair d k} (hg : A.Compatible g) (u v : Vec m) :
    ModCenter H (A.place e g R (u+v)) (A.place (G.prod e (A.J u)) g R v) := by
  apply (A.split_right e g R u v).trans
  unfold place
  rw [Law.assoc G e,← Law.assoc G g,← Law.assoc G (A.J u)]
  exact (((commute (hg u)).symm).right G _).left G e

lemma reorder (e R : Pair d k) {g : Pair d k} (hg : A.Compatible g) (l u v : Vec m) :
    ModCenter H (A.place e g R (l+u+v))
      (G.prod (G.prod e (A.J l)) (G.prod (G.prod g (A.J u)) (G.prod (A.J v) R))) := by
  rw [Law.assoc G g]
  exact (A.split_right e g R (l+u) v).trans (A.split_left _ _ hg l u)

lemma translate (e R : Pair d k) {g : Pair d k} (hg : A.Compatible g) (u v : Vec m) :
    ModCenter H (A.place e g R (u+v))
      (G.prod (conjugate G e (A.J u)) (A.place e g R v)) := by
  apply (A.split_left e R hg u v).trans
  rw [place,conjugate_move G e,Law.assoc]
  exact ModCenter.refl _

end Insertion

end Signal
end FourTerm
