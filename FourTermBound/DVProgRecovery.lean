module

public import FourTermBound.DVProgAccount
public import FourTermBound.DVProgTest
public import FourTermBound.DVProgTransfer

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

variable {W : Padded I → ℝ} {a : Padded I → Pt I.n} {f : Pt I.n → ℝ}

/-- A progression phase with nontrivial normalized correlation. The sum
is over integer indices, so the normalizing factor is the full group order. -/
def Found (I : Box) (b : ℝ) (W : Padded I → ℝ) :=
  ∃ (d : ℕ) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
      (c : Pt I.n) (Q : Quad d),
    Good I V M b ∧ exp (-(b^170))*Fintype.card (Padded I) ≤ ‖total I V M c Q W‖

theorem Found.recover (h : Found I b W) (hw : ∀ x, |W x| ≤ 1)
    (ha : ∀ x, pad I (a x) = x) :
    ∃ (m : ℕ) (F : Test m 1) (g : Orbit I.n m 1),
      Data F (4*b^185) ∧ exp (-(b^172)) ≤ |avg univ fun x => W x*g.test F (a x)| := by
  obtain ⟨d,V,M,c,Q,hg,ht⟩ := h
  obtain ⟨P,hp⟩ := rotation I V M c Q W
  obtain ⟨F,g,hf,he⟩ := hg.test c Q P
  have hc (x) : |g.test F x| ≤ 1 := by
    rw [Orbit.test,abs_of_nonneg (F.cap _ _).1]
    exact (F.cap _ _).2
  have hs := he.gain hg.proper ha hw hc
  refine ⟨_,F,g,hf,?_⟩
  rw [avg,card_univ,abs_div,Nat.abs_cast]
  exact account hg.large (by exact_mod_cast Fintype.card_pos) ht hp hs hg.shell

end DG.Progression
end FourTerm
