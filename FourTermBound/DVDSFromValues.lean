module

public import FourTermBound.DVDSDifference

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DT CX
namespace DS

variable {a b : ℕ} {r : ℝ}

lemma freeze_diff (A : Form (a+b)) (y : Vec b) (i j : Fin a) :
    A.eval (Fin.append (halfBasis i+halfBasis j) y) -
        A.eval (Fin.append (halfBasis i) y) - A.eval (Fin.append (halfBasis j) y) +
        A.eval (Fin.append (0:Vec a) y) = A.front.H i j/4 := by
  simp only [Form.separate,Form.mixed_eval,Pi.add_apply,Pi.zero_apply,mul_add,
    sum_add_distrib,add_mul,mul_zero,sum_const_zero,zero_mul,add_zero]
  linarith only [half_diff A.front i j]

theorem from_values (A : Form (a+b)) (y : Vec b)
    (h : ∀ x, UnitBox x → |A.eval (Fin.append x y)| ≤ r) (i j : Fin a) :
    |A.front.H i j| ≤ 16*r := by
  have h₀ := abs_le.mp (h 0 (fun _ => ⟨le_rfl,zero_le_one⟩))
  have h₁ := abs_le.mp (h _ (half_in i))
  have h₂ := abs_le.mp (h _ (half_in j))
  have h₃ := abs_le.mp (h _ (double_in i j))
  rw [abs_le]
  constructor <;> linarith only [freeze_diff A y i j,h₀,h₁,h₂,h₃]

end DS
end FourTerm
