module

public import FourTermBound.DVDFModuli

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}

open Grid Smoothing DQ
variable {I : Box} {m n q d : ℕ} {V : Progressions n}
  {x y v w : Pt n} {Z X Y : Pt n → ℂ}

variable {Λ : Finset (Pt n → ℂ)} {ε : ℝ}

variable {B : Finset (Pt n)}

variable {M : Finset ℕ}


variable (hb : 100 ≤ b)
include hb

lemma budget : 700*b + 2*b^18 + 2*b^21 ≤ b^22 := by
  linarith only [power_step hb (by decide : 1 < 2),power_step hb (by decide : 2 < 18),
    power_step hb (by decide : 18 < 21),power_step hb (by decide : 21 < 22),hb]

lemma narrow : exp (-(2*b^21)) ≤ 1/10 := by
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num)
    (by linarith only [add_one_le_exp (2*b^21),large hb (by decide : 0 < 21),hb])

lemma accuracy_loss (hn : (n:ℝ) ≤ b) : 2*exp (-(2*b^21))*n ≤ exp (-(b^21)) := by
  have hh : 2*(n:ℝ) ≤ exp (b^21) := by
    linarith only [hn,hb,power_step hb (by decide : 1 < 21),add_one_le_exp (b^21)]
  rw [mul_right_comm]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith

lemma large_sides (hl : V.box.Long (b^22-700*b)) (i : Fin n) :
    exp (2*b^18) ≤ exp (-(2*b^21))*V.len i := by
  have ht : 0 < (V.len i:ℝ) := by exact_mod_cast V.nonempty i
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),← exp_add,← le_log_iff_exp_le ht]
  have hh : b^22-700*b ≤ log (V.len i) := hl i
  linarith only [budget hb,hh]

lemma budget_error : 2*exp (b^20)*exp (b^20)*exp (-(b^21)) ≤ exp (-(50*b)) := by
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]) (exp_pos _).le)
    (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 1 < 20),power_step hb (by decide : 20 < 21),hb]

lemma R_small : exp (-(50*b)) ≤ 1/2 := by
  rw [exp_neg,one_div]
  exact inv_anti₀ (by norm_num) (by linarith only [hb,add_one_le_exp (50*b)])

lemma small_both (_ha : 0 ≤ a) (ha' : a ≤ exp (b^20))
    (hr : 0 ≤ r) (hr' : r ≤ exp (b^20)) :
    2*a*(r*exp (-(b^21))) ≤ exp (-(50*b)) := by
  apply le_trans _ (budget_error hb)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (mul_le_mul_of_nonneg_left ha' (by norm_num)) hr' hr (by positivity))
    (exp_pos _).le

end DF.Fourier
end FourTerm
