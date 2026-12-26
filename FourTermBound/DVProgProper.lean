module

public import FourTermBound.DVProgBox
public import FourTermBound.DVProgQuotient
public import FourTermBound.DVMeshBuild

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

def Proper (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (M : Fin d → ℕ) :=
  Set.InjOn (linear I V) (box M 8)

lemma Proper.short (h : Proper I V M) :
    Short (boxMat I V) (weight I M) := by
  intro p hp
  have hx := horizontal hp
  rw [first_row] at hx
  have hy := vertical hp le_rfl
  have hv : left d I.n p = 0 := by
    apply h hx (has_zero M (by norm_num))
    rw [← residue,hy,linear,zero_vecMul]
  have he : vecMul p (boxMat I V) = 0 := eq_pair ((first_row _).trans hv) hy
  have hd : vol (boxMat I V) ≠ 0 := abs_pos.mp (by
    rw [← size]
    exact_mod_cast Fintype.card_pos)
  have ht := index_place hd (asReal p)
  rw [place_int,he,asReal_zero,map_zero] at ht
  ext j
  exact Int.cast_injective (α:=ℝ) (by
    rw [Pi.zero_apply,Int.cast_zero]
    exact (congrFun ht j).symm)

lemma Proper.build (h : Proper I V M) (hm : ∀ i, 0 < M i) (k : ℕ)
    (hk : ((d+I.n:ℕ):ℝ) ≤ 2^k) :
    ∃ Y ω, Full (boxMat I V) (weight I M) Y ω k :=
  Mesh.build (weight_pos I hm) h.short (cosets I V) (size I V) hk

def point (I : Box) (V : Matrix (Fin d) (Fin I.n) ℤ) (c : Pt I.n) (v : Pt d) :=
  pad I c + linear I V v

lemma Proper.unique (h : Proper I V M) (hu : u ∈ box M r) (hr : r ≤ 8)
    (hv : v ∈ box M s) (hs : s ≤ 8) (he : point I V c u = point I V c v) : u = v :=
  h (box_mono hr hu) (box_mono hs hv) (add_left_cancel he)

lemma Proper.card (h : Proper I V M) (hr : r ≤ 8) :
    (box M r).card ≤ Fintype.card (Padded I) := by
  rw [← card_image_iff.mpr (h.mono (box_mono hr))]
  exact card_le_univ _

end DG.Progression
end FourTerm
