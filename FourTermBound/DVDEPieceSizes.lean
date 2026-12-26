module

public import FourTermBound.DVDEExpenses
public import FourTermBound.DVDEQuadraticControl
public import FourTermBound.DVDEPieces
public import FourTermBound.DVDELocal

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DE
variable {I : Box} {m n d k q D Q t : ℕ} {a b c u v r R L : ℝ}
  {V W : Progressions I.n} {x y : Vec I.n}

open DH Smoothing
variable {G : Law d 1} {E A K p e f M N : Vec d}

variable {X : Pt I.n → Vec d} {Z : Pt I.n → ℝ}

variable {g : Orbit I.n d k}

open Control
namespace Pieces
variable (C : Pieces I G X Z L) {z w : Pt I.n} {p' : Vec d}

structure Valid (I : Box) (d : ℕ) (L : ℝ) : Prop where
  large : 100 ≤ L
  dim : (I.n:ℝ) ≤ L
  hor : (d:ℝ) ≤ L
  long : ∀ i, 8 ≤ I.H i

variable (h : Valid I d L)
include h

lemma cap (hz : Sized I (exp L) z) (i : Fin d) :
    |(C.E z+C.s) i|+1 ≤ exp (6*L) := by
  have hl := h.large
  have hh := (slow_line h.long C.es (exp_pos _).le hz i).trans (Price.lin hl h.dim L)
  have ht : exp (3*L+L) + 2 ≤ exp (6*L) := by
    rw [show 6*L = 3*L+L+2*L by ring,exp_add (3*L+L) (2*L)]
    linarith only [mul_le_mul_of_nonneg_left
      (show 3 ≤ exp (2*L) by linarith only [hl,add_one_le_exp (2*L)]) (exp_pos (3*L+L)).le,
      one_le_exp (show 0 ≤ 3*L+L by linarith only [hl])]
  rw [Pi.add_apply]
  linarith only [abs_add_le (C.E z i) (C.s i),hh,C.small i,ht]

lemma move (hm : Sized I (exp (-(90*L))) (z-w)) :
    Bounded ((C.E z+C.s)-(C.E w+C.s)) (exp (-(80*L))) := by
  rw [add_sub_add_right_eq_sub,← map_sub]
  intro i
  exact ((slow_line h.long C.es (exp_pos _).le hm i).trans
    (Price.lin h.large h.dim _)).trans (exp_monotone (by linarith only [h.large]))

lemma variation (hz : Sized I (exp L) z) (hw : Sized I (exp L) w)
    (hm : Sized I (exp (-(90*L))) (z-w)) : |C.z z 0-C.z w 0| ≤ exp (-(80*L)) := by
  have hs : Sized I (2*exp L) (z+w) := by
    intro i
    rw [Pi.add_apply,Int.cast_add]
    exact (abs_add_le _ _).trans ((add_le_add (hz i) (hw i)).trans (by linarith))
  exact (slow_quad (h:=fun x => C.z x 0) h.long (C.zp.quad 0) (by rw [C.zp.zero];rfl)
    (fun x => by rw [C.zp.even]) (fun _ hx => C.zs _ hx 0)
    (exp_pos _).le (by positivity) hm hs).trans (Price.quad h.large h.dim)

omit h in
lemma price_A (z : Pt I.n) : HasDen C.D (C.A z) := by
  obtain ⟨U,hu,_⟩ := C.ar
  rw [hu]
  exact HasDen.dq C.pos _

end Pieces

end DE
end FourTerm
