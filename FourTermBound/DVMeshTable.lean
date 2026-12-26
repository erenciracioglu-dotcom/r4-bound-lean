module

public import FourTermBound.DVGroup
public import FourTermBound.DVDDBitDet

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

abbrev Table (n : ℕ) := Matrix (Fin n) (Fin n) ℤ

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

def real (Y : Table n) := (Int.castRingHom ℝ).mapMatrix Y
def vol (Y : Table n) := (real Y).det

lemma real_at (Y : Table n) (i j : Fin n) : real Y i j = (Y i j:ℝ) := rfl

lemma real_row (Y : Table n) (i : Fin n) : real Y i = asReal (Y i) := rfl

lemma vol_eq (Y : Table n) : vol Y = (Y.det:ℝ) := ((Int.castRingHom ℝ).map_det Y).symm

lemma vol_mul (Y A : Table n) : vol (Y*A) = vol Y * vol A := by
  rw [vol_eq,vol_eq,vol_eq,det_mul,Int.cast_mul]

lemma vol_pos (h : vol Y ≠ 0) : 1 ≤ |vol Y| := by
  rw [vol_eq] at h ⊢
  exact_mod_cast Int.one_le_abs (by exact_mod_cast h : Y.det ≠ 0)

def place (Y : Table n) : Vec n →ₗ[ℝ] Vec n where
  toFun x := vecMul x (real Y)
  map_add' := add_vecMul _
  map_smul' a x := by rw [smul_vecMul,RingHom.id_apply]

lemma place_at (Y : Table n) (x : Vec n) (i : Fin n) :
    place Y x i = ∑ j, x j * (Y j i:ℝ) := rfl

lemma place_mul (Y A : Table n) (x : Vec n) : place (Y*A) x = place A (place Y x) := by
  change vecMul x (real (Y*A)) = vecMul (vecMul x (real Y)) (real A)
  rw [vecMul_vecMul,real,map_mul]
  rfl

lemma place_int (Y : Table n) (p : Pt n) : place Y (asReal p) = asReal (vecMul p Y) := by
  ext i
  simp only [place_at,asReal,vecMul_apply,dotProduct,Matrix.col_apply,Int.cast_sum,Int.cast_mul]

lemma mul_row (Y A : Table n) (i : Fin n) : (Y*A) i = vecMul (Y i) A := rfl

def co (Y : Table n) : Vec n →ₗ[ℝ] Vec n where
  toFun x i := ((real Y).updateRow i x).det
  map_add' x y := funext fun i => by rw [det_updateRow_add,Pi.add_apply]
  map_smul' a x := funext fun i => by
    rw [det_updateRow_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

def index (Y : Table n) := (vol Y)⁻¹ • co Y

lemma index_at (Y : Table n) (x : Vec n) (i) :
    index Y x i = ((real Y).updateRow i x).det / vol Y := by
  simp only [index,LinearMap.smul_apply,Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
  rfl

lemma index_place (h : vol Y ≠ 0) (x : Vec n) : index Y (place Y x) = x := by
  ext i
  rw [index_at,show place Y x = ∑ j, x j • real Y j from vecMul_eq_sum x (real Y),
    det_updateRow_sum,smul_eq_mul]
  exact mul_div_cancel_right₀ _ h

lemma place_index (h : vol Y ≠ 0) (x : Vec n) : place Y (index Y x) = x := by
  have hi : Function.Injective (place Y) := Function.LeftInverse.injective (index_place h)
  obtain ⟨v,hv⟩ := LinearMap.surjective_of_injective hi x
  rw [← hv,index_place h]

lemma row_ne (h : vol Y ≠ 0) (i : Fin n) : Y i ≠ 0 := by
  intro he
  have ht : real Y i = 0 := by rw [real_row,he,asReal_zero]
  apply h
  change (real Y).det = 0
  exact Matrix.det_eq_zero_of_row_eq_zero i (congrFun ht)

end DG.Mesh
end FourTerm
