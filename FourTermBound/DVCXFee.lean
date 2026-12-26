module

public import FourTermBound.DVCXAxis
public import FourTermBound.DVLate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

def uScale (x : ℝ) := exp (-(x^80)/2)
def fee (x : ℝ) := exp (x^3)
def lossAxis (x : ℝ) := 3 * fee x * uScale x

lemma u_pos (x : ℝ) : 0 < uScale x := exp_pos _

lemma u_square (x : ℝ) : uScale x * uScale x = exp (-(x^80)) := by
  rw [uScale,← exp_add]
  congr 1
  ring

lemma move_price (x : ℝ) {r : ℝ} (hr : |r| ≤ exp (-(x^80))) :
    fee x / uScale x * |r| ≤ fee x * uScale x := by
  have hu := u_pos x
  rw [← u_square] at hr
  apply (mul_le_mul_of_nonneg_left hr (div_pos (exp_pos _) hu).le).trans
  rw [← mul_assoc,div_mul_cancel₀ _ hu.ne']
  exact le_rfl

lemma axis_price (hx : 100 ≤ X) (ha : (a:ℝ) ≤ X) :
    2 * (a * lossAxis X) ≤ exp (-(X^80)/3) := by
  have h₀ : 1 ≤ X := by linarith only [hx]
  have ht : 6*(a:ℝ) ≤ exp (6*X) := by linarith only [add_one_le_exp (6*X),ha]
  rw [lossAxis,show 2 * (a * (3*fee X*uScale X)) = 6*a*(fee X*uScale X) by ring]
  apply (mul_le_mul_of_nonneg_right ht (by unfold fee uScale; positivity)).trans
  rw [fee,uScale,← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hx (by decide : 3 < 80),le_self_pow₀ h₀ (by decide : (3:ℕ) ≠ 0),hx]

end CX
end FourTerm
