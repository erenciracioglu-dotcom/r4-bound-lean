module

public import FourTermBound.DVPieceDistance

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DN.Parts
variable {n q M : ℕ} {V : Progressions n}


def Cell (V : Progressions n) (i : Fin n) (r : ℝ) :=
  (V.base i:ℝ) - (V.step:ℝ)/2 ≤ r ∧
  r ≤ (V.base i:ℝ) - (V.step:ℝ)/2 + (V.len i:ℝ)*V.step

variable {i : Fin n} {r s : ℝ}

lemma cell_size (hr : Cell V i r) (hs : Cell V i s) :
    |r-s| ≤ (V.len i:ℝ)*V.step := by
  rw [abs_le]
  constructor <;> linarith only [hr.1,hr.2,hs.1,hs.2]

lemma on_cell {z : ℤ} (hz : z ∈ V.axis i) : Cell V i z := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
  obtain ⟨hl,hu⟩ := mem_Ico.mp hj
  have ht : (j:ℝ)+1 ≤ V.len i := by exact_mod_cast (show j+1 ≤ V.len i by omega)
  have he : (0:ℝ) ≤ j := by exact_mod_cast hl
  have hp := Nat.cast_nonneg (α:=ℝ) V.step
  unfold Cell
  push_cast
  constructor <;> linarith only [hp,mul_nonneg hp he,mul_le_mul_of_nonneg_left ht hp]

namespace Plan
variable (P : Plan V q M) {x y : Fin n → ℕ}

lemma cell_inside (hx : x ∈ P.starts) (hi : M^4 ≤ V.len i)
    (hr : Cell (P.piece x) i r) : Cell V i r := by
  obtain ⟨hl,hu⟩ := (P.group i).long hi _ (P.at_start hx i)
  have ht : (x i:ℝ)+(q:ℝ)*(P.group i).len ≤ V.len i := by exact_mod_cast hu
  have hd : (q:ℝ) ≤ x i := by exact_mod_cast hl
  have hq : (1:ℝ) ≤ q := by exact_mod_cast P.step
  have hp := Nat.cast_nonneg (α:=ℝ) V.step
  simp only [Cell,piece,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hr
  constructor <;> linarith only [hr.1,hr.2,hp,mul_le_mul_of_nonneg_left ht hp,
    mul_le_mul_of_nonneg_left hd hp,mul_le_mul_of_nonneg_left hq hp]

lemma overlap (hr : Cell (P.piece x) i r) (hs : Cell (P.piece y) i r) :
    x i ≤ y i + q*(P.group i).len := by
  have ht : 0 < (V.step:ℝ) := by exact_mod_cast V.positive
  simp only [Cell,piece,Nat.cast_mul,Int.cast_add,Int.cast_mul,Int.cast_natCast] at hr hs
  have he : (x i:ℝ) ≤ y i + (q:ℝ)*(P.group i).len := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [hr.1,hs.2]
  exact_mod_cast he

end Plan
end DN.Parts
end FourTerm
