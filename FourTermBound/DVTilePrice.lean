module

public import FourTermBound.DVTilePhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DG.Tile
variable {n k d m : ℕ} {b r L s t : ℝ} {u v y z : Vec d}
  {x x' : Vec (d+d)} {p q : Pt d}

variable {W R : Vec d → ℝ} {P : Pulse}

lemma price (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b) :
    1 + 20*d + 2*(d*(10+exp b)) + exp b ≤ exp (3*b) := by
  have he : 100 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  have ha : (d:ℝ) ≤ exp b := by linarith only [hd,add_one_le_exp b]
  rw [show 3*b = b+b+b by ring,exp_add,exp_add]
  linarith only [he,ha,mul_le_mul_of_nonneg_right ha (exp_pos b).le,
    mul_le_mul_of_nonneg_right he (exp_pos b).le,
    mul_le_mul_of_nonneg_right he (show 0 ≤ exp b*exp b by positivity)]

lemma allowance (hb : 100 ≤ b) : exp b + 8*exp (3*b) ≤ exp (4*b) := by
  rw [show 4*b = b+3*b by ring,exp_add b (3*b)]
  have hu : 10 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  linarith only [exp_monotone (show b ≤ 3*b by linarith only [hb]),
    mul_le_mul_of_nonneg_right hu (exp_pos (3*b)).le,exp_pos (3*b)]

lemma product_change {w a w' a' : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hw : 0 ≤ w') (hw' : w' ≤ 1) (he : |w-w'| ≤ s) (hf : |a-a'| ≤ t) :
    w*a - w'*a' ≤ s+t := by
  rw [show w*a-w'*a'=(w-w')*a+w'*(a-a') by ring]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_right (le_abs_self _) ha).trans
      ((mul_le_of_le_one_right (abs_nonneg _) ha').trans he)
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) hw).trans
    ((mul_le_of_le_one_left (abs_nonneg _) hw').trans hf)

end DG.Tile
end FourTerm
