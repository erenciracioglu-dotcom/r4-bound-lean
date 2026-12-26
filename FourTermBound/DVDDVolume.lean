module

public import FourTermBound.DVDDArray
public import Mathlib.LinearAlgebra.Matrix.Block

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

variable {F : Bi (Twin m d)} {A : Line m d} {q' : ℕ}

open Matrix
namespace Volume
variable {W : Fin (m+d) → Twin m d} {v : Twin m d} {i j : Fin (m+d)}
  {ω : Vec (m+d)}

def pack : Twin m d →ₗ[ℝ] Vec (m+d) where
  toFun v := Fin.append v.1 v.2
  map_add' x y := by
    ext i
    cases i using Fin.addCases <;> simp
  map_smul' c x := by
    ext i
    cases i using Fin.addCases <;> simp

lemma left (v : Twin m d) (i : Fin m) : pack v (Fin.castAdd d i) = v.1 i :=
  Fin.append_left _ _ i

lemma right (v : Twin m d) (i : Fin d) : pack v (Fin.natAdd m i) = v.2 i :=
  Fin.append_right _ _ i

lemma injective : Function.Injective (pack (m:=m) (d:=d)) := by
  intro v w he
  apply Prod.ext
  · ext i
    rw [← left,← left,he]
  ext i
  rw [← right,← right,he]

def rows (W : Fin (m+d) → Twin m d) := Matrix.of fun i => pack (W i)
def vol (W : Fin (m+d) → Twin m d) := (rows W).det

lemma row_at (W : Fin (m+d) → Twin m d) (i) : rows W i = pack (W i) := rfl

lemma replace (W : Fin (m+d) → Twin m d) (i) (v : Twin m d) :
    rows (Function.update W i v) = (rows W).updateRow i (pack v) := by
  ext j k
  rw [updateRow_apply,rows,Matrix.of_apply,Function.update_apply]
  split <;> rfl

/-- The cofactor functional with row i replaced by the argument. -/
def co (W : Fin (m+d) → Twin m d) : Twin m d →ₗ[ℝ] Vec (m+d) where
  toFun v i := ((rows W).updateRow i (pack v)).det
  map_add' x y := funext fun i => by rw [map_add,det_updateRow_add,Pi.add_apply]
  map_smul' a x := funext fun i => by
    rw [map_smul,det_updateRow_smul,Pi.smul_apply,RingHom.id_apply,smul_eq_mul]

lemma co_at (W : Fin (m+d) → Twin m d) (v : Twin m d) (i) :
    co W v i = vol (Function.update W i v) := by rw [vol,replace]; rfl

lemma co_self (W : Fin (m+d) → Twin m d) (i) : co W (W i) i = vol W := by
  rw [co_at,Function.update_eq_self]

lemma co_other (h : j ≠ i) : co W (W j) i = 0 :=
  det_updateRow_eq_zero (M:=rows W) h

def coordinates (W : Fin (m+d) → Twin m d) := (vol W)⁻¹ • co W

lemma coordinates_at (v : Twin m d) (i) : coordinates W v i = co W v i / vol W := by
  simp [coordinates,div_eq_inv_mul]

end Volume

end DD
end FourTerm
