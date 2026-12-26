module

public import FourTermBound.DVCXFormBound
public import FourTermBound.DVCXFreeze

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

lemma unit_lip (hc : ∀ x, UnitBox x → |f.eval x| ≤ C)
    (hh : ∀ i j, |f.H i j| ≤ C) : UnitLip f.eval (m*((3+m)*C)) := by
  intro x y hx hy r hr he
  have h₁ (i : Fin m) : |f.row i x * x i - f.row i y * y i| ≤ m*(C*r) + m*C*r := by
    rw [show f.row i x * x i - f.row i y * y i =
      (f.row i x - f.row i y)*x i + f.row i y*(x i-y i) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (unit_coord hx i)).trans
      (row_diff hh i hr he)) ((mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (row_bound hh i hy) hr))
  have h₂ (i : Fin m) : |f.component i x - f.component i y| ≤ ((3+m)*C)*r := by
    rw [component,component,add_sub_add_comm,← mul_sub,← sub_div]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have ht := (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (front_linear hc hh i) hr)
    linarith only [ht,h₁ i]
  change |(f.c+∑ i, f.component i x) - (f.c+∑ i, f.component i y)| ≤ _
  rw [add_sub_add_left_eq_sub,← sum_sub_distrib,mul_assoc (m:ℝ)]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s:=univ) (fun i _ => h₂ i)

lemma append_lip (y : Vec n) (hc : ∀ x, UnitBox x → |A.eval (Fin.append x y)| ≤ C)
    (hh : ∀ i j, |A.front.H i j| ≤ C) :
    UnitLip (fun x => A.eval (Fin.append x y)) (m*((3+m)*C)) := by
  simp_rw [← A.freeze_eval] at hc ⊢
  exact unit_lip hc hh

end CX.Form
end FourTerm
