module

public import FourTermBound.DVProgSite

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

def window (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (Y : Table (d+I.n)) (b : ℝ) := Mesh.cut (weight I M) (Y*boxMat I V) b

lemma active (h : Full (boxMat I V) (weight I M) Y ω (depth b))
    (hv : v ∈ box M 1) (he : pad I x = point I V c v) :
    ∃ p, window I V M Y b (lift I V Y c x-asReal p) = 1 ∧ arg d I.n Y p = v := by
  obtain ⟨p,hp⟩ := hit h.onto he
  refine ⟨p,?_,?_⟩
  · apply on_cut h.scale
    rw [moved h,hp]
    exact scaled (by rwa [left_pair]) (right_pair _ _) zero_le_one
  rw [← shift_left (c:=c) (x:=x) (I:=I) (V:=V),hp,left_pair]

lemma inside (h : Full (boxMat I V) (weight I M) Y ω (depth b))
    (hp : window I V M Y b (lift I V Y c x-asReal p) ≠ 0) :
    ∃ v ∈ box M (1+slack b), pad I x = point I V c v := by
  have he := cut_support h.scale hp
  rw [moved h] at he
  have ht := horizontal he
  rw [shift_left] at ht
  exact ⟨_,ht,shift_right _ (vertical he (by linarith only [slack_le b]))⟩

structure Realizes (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ)
    (b : ℝ) (c : Pt I.n) (Q : Quad d) (P : Tile.Pulse) (f : Pt I.n → ℝ) : Prop where
  value : ∀ x v, v ∈ box M 1 → pad I x = point I V c v → f x = P.read (Q.eval v)
  outside : ∀ x, (∀ v ∈ box M (1+slack b), pad I x ≠ point I V c v) → f x = 0

end DG.Progression
end FourTerm
