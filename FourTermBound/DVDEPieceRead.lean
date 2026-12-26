module

public import FourTermBound.DVDEPieceSizes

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

def reduced (G : Law d 1) (X : Pt n → Vec d) (Z : Pt n → ℝ) (x : Pt n) (p : Vec d) :=
  Z x - G.cross (X x) p 0

lemma read_eq (z : Pt I.n) (p : Vec d) :
    reduced G X Z z p = C.c z + C.z z 0 + C.t z 0 +
      adjust G (C.E z+C.s) (C.K z) (C.A z) p := by
  rw [reduced,C.vert,C.horiz,adjust]
  ring

lemma compare (h : Valid I d L) (hg : LowLaw G L) (hz : Sized I (exp L) z)
    (hw : Sized I (exp L) w) (hm : Sized I (exp (-(90*L))) (z-w))
    (hx : Matches (C.D*(q*C.D)) z w) (hM : Whole (q*C.D) M)
    (hf : Bounded (C.K z-C.K w-M) (exp (-(80*L))))
    (hc : ModSmall q (exp (-(80*L))) (C.c z-C.c w))
    (hpp : HasDen C.D p) (hp' : Whole 1 (p'-p))
    (hp : Bounded (X w-p) 1) (hr : Bounded ((X z-p')-(X w-p)) (1/4)) :
    ModSmall q (exp (-(70*L))) (reduced G X Z z p' - reduced G X Z w p) := by
  have hA := congruent C.ar C.pos hx
  have ht := congruent (q:=q) C.tr C.pos (z:=z) (w:=w) (by
    intro i
    exact dvd_trans (by push_cast; exact mul_dvd_mul_left _ (dvd_mul_right _ _)) (hx i))
  have h₁ : Bounded ((C.E w+C.s+C.K w+C.A w-p)-(C.E w+C.s)) (exp (6*L)) := by
    rw [← C.horiz]
    intro i
    apply (abs_sub ((X w-p) i) ((C.E w+C.s) i)).trans
    linarith only [hp i,C.cap h hw i]
  rw [C.horiz z,C.horiz w] at hr
  have h₂ := chart_pair hg (exp_pos _).le (exp_pos _).le C.low C.iso
    (C.fits w) (C.fits z) hM hA (C.price_A w) (C.price_A z) hpp hp'
    (fun i => by linarith only [C.cap h hz i]) h₁ hr (C.move h hm) hf
    (Price.small h.large) (Price.lift h.large h.hor)
  rw [C.read_eq,C.read_eq,add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  exact (((hc.add (.small q (C.variation h hz hw hm))).add
    (ht 0).exact).add h₂).grow (Price.reduced h.large)

end Pieces

end DE
end FourTerm
