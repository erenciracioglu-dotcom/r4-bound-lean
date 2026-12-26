module

public import FourTermBound.DVProgArray
public import FourTermBound.DVMeshFiber
public import FourTermBound.DVDGPadded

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

def linear (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (v : Pt d) :=
  pad I (vecMul v V)

def coset (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (p : Pt (d+I.n)) :=
  pad I (right d I.n p) - linear I V (left d I.n p)

lemma residue (p : Pt (d+I.n)) :
    pad I (right d I.n (vecMul p (boxMat I V))) = linear I V (left d I.n p) := by
  ext j
  rw [pad_apply,last_row,Int.cast_add,Int.cast_mul]
  have he : (periods I j:ZMod (4*I.H j)) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr dvd_rfl
  rw [he,zero_mul,add_zero]
  rfl

lemma exists_pair (he : pad I x = linear I V v) :
    ∃ p, vecMul p (boxMat I V) = Fin.append v x := by
  have hh (j : Fin I.n) : periods I j ∣ x j-vecMul v V j := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    rw [Int.cast_sub,sub_eq_zero]
    exact congrFun he j
  choose w hw using hh
  refine ⟨Fin.append v w,eq_pair ?_ ?_⟩
  · rw [first_row,left_pair,left_pair]
  rw [right_pair]
  ext j
  rw [last_row,left_pair,right_pair,← hw j]
  omega

lemma cosets (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) :
    Classes (boxMat I V) (coset I V) := by
  intro p q he
  rw [← split (p-q)]
  apply exists_pair
  have hh : left d I.n (p-q) = left d I.n p-left d I.n q := rfl
  have ht : right d I.n (p-q) = right d I.n p-right d I.n q := rfl
  rw [hh,ht,linear,sub_vecMul,map_sub,map_sub]
  unfold coset linear at he
  rw [sub_eq_iff_eq_add.mp he]
  abel

lemma size (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) :
    (Fintype.card (Padded I):ℝ) = |vol (boxMat I V)| := by
  rw [padded_card,vol_eq,box_det]
  simp only [periods,← Nat.cast_prod,Int.cast_natCast,Nat.abs_cast]

end DG.Progression
end FourTerm
