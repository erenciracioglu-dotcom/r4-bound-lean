module

public import FourTermBound.DVDESpaceClose
public import FourTermBound.DVDEPieceRead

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

variable {B : ℕ}

theorem response (h : Valid I d L) (hg : LowLaw G L) (hz : Sized I (exp L) z)
    (hw : Sized I (exp L) w) (hq : 0 < q) (hq' : (q:ℝ) ≤ exp L)
    (ha : Together (C.args q) (exp (-(100*L))) z w)
    (u v : Pt d) (hp : Bounded (X w-asReal u) 1)
    (hr : Bounded ((X z-asReal v)-(X w-asReal u)) (1/4)) :
    ModSmall q (exp (-(70*L)))
      (reduced G X Z z (asReal v) - reduced G X Z w (asReal u)) := by
  have hl := h.large
  obtain ⟨h₀,hc⟩ := ha.both
  obtain ⟨h₁,hk⟩ := h₀.both
  obtain ⟨hs,ht⟩ := h₁.both
  have hd := C.pos
  have hh : 0 < q*C.D := Nat.mul_pos hq hd
  have hx := res_match (Nat.mul_pos hd hh)
    (((slot hl (C.slot_price hq')).trans (Price.small hl)).trans_lt (by norm_num)) ht
  obtain ⟨M,hM,hm⟩ := rise_close hh hk
  refine C.compare h hg hz hw (space_close hl hz hw hs) hx hM (fun i => (hm i).trans ?_)
    ((unscale_mod (a:=C.c z) (b:=C.c w) hq
      (hc _ (mem_singleton_self _))).grow ?_) (.int _ _) (fun i => ?_) hp hr
  · exact slot hl ((denom_prod hq' C.price).trans (exp_monotone (by linarith only [hl])))
  · exact slot hl (hq'.trans (exp_monotone (by linarith only [hl])))
  exact (Times.int (v i)).sub (.int (u i))

end Pieces

end DE
end FourTerm
