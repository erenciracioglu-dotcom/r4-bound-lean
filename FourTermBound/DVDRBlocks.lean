module

public import FourTermBound.DVDRPairForm

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ}

namespace Pairs
variable (D : Pairs a l m κ)

lemma submatrix (i v : Fin a) (k s : Fin l) :
    (D.forms v).H (D.row i k) (D.col i s) =
      if v = i ∧ k = s then D.coeff i k else 0 := by
  simp only [forms,onePair,basis,D.disjoint,D.disjoint',ite_false,zero_mul,add_zero,D.row_eq,
    D.col_eq]
  by_cases hv : v = i
  · subst v
    simp [mul_ite]
    split_ifs with h h' <;> simp_all
  simp [hv]

def blocks : CX.Blocks D.forms l κ where
  row := D.row
  col := D.col
  diag i j := by simpa [D.submatrix] using D.large i j
  off i j k h v := by simp [D.submatrix,h]
  free i j v h := by simp [D.submatrix,h]

end Pairs
end DR
end FourTerm
