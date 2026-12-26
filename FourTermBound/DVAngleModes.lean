module

public import FourTermBound.DVAngleGrid

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

open Fejer Fourier


variable {W : Test 0 k}

def mode (b : ℝ) (W : Test 0 k) (u : Pt k) :=
  (weight (points (order b) k) u:ℂ) * coef W u 0


lemma mode_bound (b : ℝ) (W : Test 0 k) (u : Pt k) : ‖mode b W u‖ ≤ 1 := by
  rw [mode,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg
    (by unfold weight; positivity)]
  apply (mul_le_of_le_one_right (by unfold weight; positivity)
    (show ‖coef W u 0‖ ≤ 1 from Integral.cap (raw_cap W u 0))).trans
  exact weight_le _ _

lemma mode_approx (hb : 100 ≤ b) (hw : Data W b) (z : Vec k) :
    ‖(W.F 0 z:ℂ)-∑ u ∈ band b k, mode b W u * wave (rowValue u z)‖ ≤ exp (-b) := by
  apply (Fejer.uniform (order_pos b) hw (exp_pos (-(3*b))) 0 z).trans
  have hk : (k:ℝ) ≤ exp b := hw.central.trans (by linarith only [add_one_le_exp b])
  have ht : (k:ℝ) / order b ≤ exp b / exp (10*b) :=
    (div_le_div_of_nonneg_right hk (Nat.cast_nonneg _)).trans
      (div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _) (Nat.le_ceil _))
  apply (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ 1/exp (-(3*b))^2))).trans
  rw [← exp_add,one_div,sq,← exp_add,← exp_neg,← exp_sub,← exp_add]
  have he : 2*exp (-(2*b)) ≤ exp (-b) := by
    apply (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp b by linarith only [add_one_le_exp b,hb]) (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    linarith
  rw [show b+ -(3*b) = -(2*b) by ring]
  apply le_trans _ he
  rw [two_mul (exp (-(2*b)))]
  apply add_le_add (le_refl _)
  rw [exp_le_exp]
  linarith

end Signal
end FourTerm
