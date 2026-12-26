module

public import FourTermBound.DVProgAffine
public import FourTermBound.DVProgWindow
public import FourTermBound.DVTileData

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

variable {Q : Quad d} {P : Tile.Pulse}

theorem Good.test (h : Good I V M b) (c : Pt I.n) (Q : Quad d) (P : Tile.Pulse) :
    ∃ (F : Test ((d+I.n)+(d+I.n)) 1) (g : Orbit I.n ((d+I.n)+(d+I.n)) 1),
      Data F (4*b^185) ∧ Realizes I V M b c Q P (g.test F) := by
  obtain ⟨Y,ω,hf⟩ := h.basis
  obtain ⟨Q',hq⟩ := arg_quad Q Y
  have ha := affine I V Y c
  have hw : Tile.Window (window I V M Y b) (b^185) :=
    hf.window h.large h.dim h.ratio
  have hp : 1 ≤ b := by linarith only [h.large]
  have hb : 100 ≤ b^185 := h.large.trans (le_self_pow₀ hp (by decide))
  have hd : ((d+I.n:ℕ):ℝ) ≤ b^185 := h.dim.trans (pow_le_pow_right₀ hp (by decide))
  refine ⟨Tile.test (Tile.corr Q') P hw,Tile.orbit Q' ha,
    Tile.data P hb hd hw (Tile.tame Q' hb hd (fun _ => hf.support h.large h.dim)),?_⟩
  constructor
  · intro x v hv he
    obtain ⟨p,hp,ht⟩ := active hf hv he
    rw [Tile.at_index Q' ha P hw x (show window I V M Y b (lift I V Y c x-asReal p) ≠ 0
      from hp.trans_ne one_ne_zero),hp,one_mul,show Q'.eval p = Q.eval (arg d I.n Y p) from hq p,ht]
  intro x hx
  apply Tile.outside
  intro p
  by_contra hp
  obtain ⟨v,hv,he⟩ := inside hf hp
  exact hx v hv he

end DG.Progression
end FourTerm
