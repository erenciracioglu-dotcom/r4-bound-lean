module

public import FourTermBound.DVInsertion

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

namespace Insertion
variable (A : Insertion F.G H m)

lemma periodic (hq : 0 < q) (hi : A.Integral q) (e g : Pair d k)
    (u : Pt d) (v : Pt k) (w : Vec m) (p : Pt m) :
    equivalent F H (A.place e g (DQ.pair q u v) (w+asReal p))
      (A.place e g (DQ.pair q u v) w) := by
  obtain ⟨x,z,hp⟩ := hi p
  apply ((A.split_right e g _ w (asReal p)).agrees F).trans
  rw [hp,place,place]
  simp only [← Law.assoc]
  have hm := pass_right (H:=H) F hq x z u v (F.G.prod (F.G.prod e g) (A.J w))
  rw [← Law.assoc] at hm
  exact hm.symm

lemma periodic_read (hq : 0 < q) (hi : A.Integral q) (e g : Pair d k)
    (u : Pt d) (v : Pt k) (w : Vec m) (p : Pt m) :
    (projected F H).read (A.place e g (DQ.pair q u v) (w+asReal p)) =
      (projected F H).read (A.place e g (DQ.pair q u v) w) :=
  projected_same F H (A.periodic hq hi e g u v w p)

lemma at_residue (hq : 0 < q) {u u' : Pt d} {v v' : Pt k}
    (hu : Smoothing.Matches (q^2) u u') (hv : Smoothing.Matches (q^2) v v')
    (e g : Pair d k) (w : Vec m) :
    equivalent F H (A.place e g (DQ.pair q u v) w)
      (A.place e g (DQ.pair q u' v') w) := by
  obtain ⟨x,z,hp⟩ := DQ.pair_change F.G hq (dvd_refl _) hu hv
  rw [hp,place,place]
  simp only [← Law.assoc]
  exact (equivalent.right_lattice _ _ _ _).symm

end Insertion

end Signal
end FourTerm
