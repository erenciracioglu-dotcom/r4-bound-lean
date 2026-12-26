module

public import FourTermBound.DVProgGood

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

def raw (d : ℕ) (c x : Pt n) : Pt (d+n) := Fin.append 0 (c-x)

def arg (d n : ℕ) (Y : Table (d+n)) (p : Pt (d+n)) := -left d n (vecMul p Y)

def lift (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (Y : Table (d+I.n))
    (c x : Pt I.n) := Mesh.index (Y*boxMat I V) (asReal (raw d c x))

def shift (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (Y : Table (d+I.n))
    (c x : Pt I.n) (p : Pt (d+I.n)) := raw d c x - vecMul p (Y*boxMat I V)

lemma shift_left (p : Pt (d+I.n)) :
    left d I.n (shift I V Y c x p) = arg d I.n Y p := by
  change left d I.n (raw d c x)-left d I.n (vecMul p (Y*boxMat I V)) = _
  rw [raw,left_pair,← vecMul_vecMul,first_row,zero_sub]
  rfl

lemma shift_right (p : Pt (d+I.n)) (he : right d I.n (shift I V Y c x p) = 0) :
    pad I x = point I V c (arg d I.n Y p) := by
  change right d I.n (raw d c x)-right d I.n (vecMul p (Y*boxMat I V)) = 0 at he
  rw [raw,right_pair,← vecMul_vecMul] at he
  have ht := congrArg (pad I) (sub_eq_zero.mp he)
  rw [map_sub,residue,linear] at ht
  rw [point,arg,linear,neg_vecMul,map_neg,← sub_eq_add_neg,← ht,sub_sub_cancel]

lemma hit (h : Generates Y) (he : pad I x = point I V c v) :
    ∃ p, shift I V Y c x p = Fin.append v 0 := by
  have hh : pad I (c-x) = linear I V (-v) := by
    rw [map_sub,he,point,linear,linear,neg_vecMul,map_neg]
    abel
  obtain ⟨u,hu⟩ := exists_pair hh
  obtain ⟨p,hp⟩ := h u
  refine ⟨p,?_⟩
  rw [shift,← vecMul_vecMul,hp,hu,raw]
  ext j
  cases j using Fin.addCases <;> simp only [Pi.sub_apply,Fin.append_left,Fin.append_right,
    Pi.zero_apply,Pi.neg_apply,zero_sub,neg_neg,sub_self]

lemma moved (h : Full (boxMat I V) (weight I M) Y ω (depth b)) (c x : Pt I.n)
    (p : Pt (d+I.n)) :
    place (Y*boxMat I V) (lift I V Y c x-asReal p) = asReal (shift I V Y c x p) := by
  rw [map_sub,lift,place_index h.joint,place_int,shift]
  ext i
  simp [asReal]

end DG.Progression
end FourTerm
