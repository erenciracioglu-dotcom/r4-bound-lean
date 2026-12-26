module

public import FourTermBound.DVMeshControl
public import FourTermBound.DVMeshSaturation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

structure Full (A : Table n) (L : Vec n) (Y : Table n) (ω : Vec n) (k : ℕ)
     : Prop extends Family A L Y ω where
  short : Short A L
  scale : ∀ i, 0 < L i
  onto : Generates Y
  det : vol A ≠ 0
  widths : (∏ i, ω i)*(∏ j, L j) ≤ price n k*|vol A|

lemma Full.joint (h : Full A L Y ω k) : vol (Y*A) ≠ 0 := by
  rw [vol_mul]
  exact mul_ne_zero h.nz h.det

lemma Full.backward (h : Full A L Y ω k) (hx : Scale L x s) (hs : 0 ≤ s) :
    Bounded (index (Y*A) x) (n.factorial*price n k*s) := by
  intro i
  have hp : 0 ≤ price n k := by unfold price initial; positivity
  have he : |vol A| ≤ |vol (Y*A)| := by
    rw [vol_mul,abs_mul]
    exact le_mul_of_one_le_left (abs_nonneg _) (vol_pos h.nz)
  rw [index_at,abs_div,div_le_iff₀ (abs_pos.mpr h.joint)]
  apply (h.toFamily.minor h.scale h.short hx hs i).trans
  have ht := h.widths.trans (mul_le_mul_of_nonneg_left he hp)
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hs)
    (Nat.cast_nonneg n.factorial)).trans_eq (by ring)

lemma Full.direct (h : Full A L Y ω k) (hA : |vol A| ≤ r * ∏ j, L j)
    (hz : Bounded z s) (hs : 0 ≤ s) :
    Scale L (place (Y*A) z) (n*(price n k*r)*s) := by
  have hp : 0 ≤ price n k := by unfold price initial; positivity
  have ht : (∏ i, ω i) ≤ price n k*r := by
    apply le_of_mul_le_mul_right _ (prod_pos (s:=univ) fun j _ => h.scale j)
    rw [mul_assoc]
    exact h.widths.trans (mul_le_mul_of_nonneg_left hA hp)
  exact (h.toFamily.forward h.scale h.short hz hs).mono h.scale
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg _)) hs)

lemma Full.tight (h : Full A L Y ω k) : Short (Y*A) L := by
  intro p hp
  have he : vecMul p Y = 0 := h.short _ (by rwa [vecMul_vecMul])
  have ht := index_place h.nz (asReal p)
  rw [place_int,he,asReal_zero,map_zero] at ht
  ext i
  exact Int.cast_injective (α:=ℝ) (by
    rw [Pi.zero_apply,Int.cast_zero]
    exact (congrFun ht i).symm)

end DG.Mesh
end FourTerm
