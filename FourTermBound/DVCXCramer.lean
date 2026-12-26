module

public import FourTermBound.DVCXRatio
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Adjugate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Fin m → Vec m → ℝ} {p : Fin m → Vec m → ℝ} {z u : ℝ}

variable {A : Vec m → Matrix ι ι ℝ} {d : Vec m → ι → ℝ}

lemma det_line (ha : ∀ i j, LinePoly (fun x => A x i j) n) :
    LinePoly (fun x => (A x).det) (Fintype.card ι*n) := by
  simp_rw [Matrix.det_apply']
  apply LinePoly.sum
  intro σ
  apply LinePoly.cmul
  exact LinePoly.prod fun i => ha (σ i) i

lemma cramer_line (ha : ∀ i j, LinePoly (fun x => A x i j) n)
    (hd : ∀ i, LinePoly (fun x => d x i) n) (i : ι) :
    LinePoly (fun x => (A x).cramer (d x) i) (Fintype.card ι*n) := by
  simp_rw [Matrix.cramer_apply]
  apply det_line
  intro j k
  simp_rw [Matrix.updateCol_apply]
  by_cases hk : k = i
  · simp [hk]
    exact hd j
  simp [hk]
  exact ha j k

lemma solve_det (A : Matrix ι ι ℝ) (b : ι → ℝ) (ha : A.det ≠ 0) (i : ι) :
    (∑ j, A i j * (A.cramer b j / A.det)) = b i := by
  simp_rw [← mul_div_assoc]
  rw [← sum_div]
  change A.mulVec (A.cramer b) i / A.det = b i
  rw [Matrix.mulVec_cramer,Pi.smul_apply,smul_eq_mul,mul_div_cancel_left₀ _ ha]

def gram (z : ℝ) (G : ι → Fin m → Vec m → ℝ) (x : Vec m) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (if i = j then z^2 else 0) + ∑ k, G i k x * G j k x

lemma gram_pos (hz : 0 < z) (G : ι → Fin m → Vec m → ℝ) (x : Vec m) :
    0 < (gram z G x).det := by
  let A : Matrix (Fin m) ι ℝ := Matrix.of fun k i => G i k x
  have he : gram z G x = z^2 • (1 : Matrix ι ι ℝ) + A.conjTranspose * A := by
    ext i j
    simp [gram,Matrix.one_apply,Matrix.mul_apply,A,mul_ite]
  rw [he]
  exact ((Matrix.PosDef.one.smul (sq_pos_of_pos hz)).add_posSemidef
    (Matrix.posSemidef_conjTranspose_mul_self A)).det_pos

end CX
end FourTerm
