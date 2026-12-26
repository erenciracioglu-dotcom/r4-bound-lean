module

public import FourTermBound.DVCXHessian
public import FourTermBound.DVRawLip

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace CX.Form
variable {m n : ℕ} (A : Form (m+n))

open DT
variable {C : ℝ} {f : Form m}

lemma basis_in (i : Fin m) : UnitBox (basis i) :=
  fun j => by unfold basis; split <;> constructor <;> norm_num

lemma front_linear (hc : ∀ x, UnitBox x → |f.eval x| ≤ C)
    (hh : ∀ i j, |f.H i j| ≤ C) (i : Fin m) : |f.l i| ≤ 3*C := by
  have h₀ := hc 0 (fun _ => ⟨le_rfl,zero_le_one⟩)
  have h₁ := hc _ (basis_in i)
  simp [eval,basis,sum_add_distrib,← sum_div] at h₀ h₁
  have ht := abs_nonneg (f.H i i)
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp (hh i i),ht,hh i i]

lemma unit_coord {x : Vec m} (hx : UnitBox x) (i : Fin m) : |x i| ≤ 1 :=
  (abs_of_nonneg (hx i).1).trans_le (hx i).2

lemma row_bound (hh : ∀ i j, |f.H i j| ≤ C) (i : Fin m) {x : Vec m} (hx : UnitBox x) :
    |f.row i x| ≤ m*C := by
  apply (abs_sum_le_sum_abs _ _).trans
  have h (k : Fin m) : |f.H i k * x k| ≤ C := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (unit_coord hx k)).trans (hh i k)
  simpa using sum_le_sum (s:=univ) fun k _ => h k

lemma row_diff (hh : ∀ i j, |f.H i j| ≤ C) (i : Fin m) {x y : Vec m} {r : ℝ}
    (hr : 0 ≤ r) (he : ∀ i, |x i-y i| ≤ r) :
    |f.row i x - f.row i y| ≤ m*(C*r) := by
  simp only [row,← sum_sub_distrib,← mul_sub]
  apply (abs_sum_le_sum_abs _ _).trans
  have h (k : Fin m) : |f.H i k * (x k-y k)| ≤ C*r := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (he k) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (hh i k) hr)
  simpa using sum_le_sum (s:=univ) fun k _ => h k

end CX.Form
end FourTerm
