module

public import FourTermBound.DVGridBill
public import FourTermBound.DVClipResidual

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DP
variable {α : Type} {s : Finset α} {M θ : ℝ} {f a : α → ℝ}

variable {Good Atom : (α → ℝ) → Prop} {n k : ℕ}

variable {b : ℝ} (D : Model s (level b) (rate b) Atom Good f)

lemma rate_inv (b : ℝ) : 1 / rate b = exp (b^9000) := by
  rw [rate,exp_neg,one_div,inv_inv]

lemma rate_sq (b : ℝ) : 1 / rate b^2 = exp (2*b^9000) := by
  rw [one_div,← inv_pow,← one_div,rate_inv,sq,← exp_add,two_mul]

lemma triple (hb : 100 ≤ b) :
    3*exp (2*b^9000) ≤ exp (b^9001) := by
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 2] : 3 ≤ exp 2)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 9000 < 9001),
    one_le_pow₀ (by linarith only [hb] : 1 ≤ b) (n:=9000)]

lemma Model.complex_price (hb : 100 ≤ b) :
    2*(D.n:ℝ) + (D.n:ℝ)*rate b ≤ exp (b^9001) := by
  have hn := D.count
  have hp := Model.price (D:=D) (rate_pos b)
  rw [rate_sq] at hn
  rw [rate_inv] at hp
  apply le_trans _ (triple hb)
  linarith only [hn,hp,exp_monotone (show b^9000 ≤ 2*b^9000 by
    linarith only [show 0 ≤ b^9000 by positivity])]

lemma Model.tail_range (hb : 100 ≤ b) (hf : ∀ x ∈ s, |f x| ≤ 1) (x : α) (hx : x ∈ s) :
    |D.R x| ≤ exp (b^9001) := by
  apply (D.range (rate_pos b) hf x hx).trans
  rw [rate_inv,level]
  have hn : b^9000 ≤ 2*b^9000 := by linarith only [show 0 ≤ b^9000 by positivity]
  have hl := pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide : 24 ≤ 9000)
  apply le_trans _ (triple hb)
  linarith only [exp_monotone hn,exp_monotone (hl.trans hn),
    one_le_exp (show 0 ≤ 2*b^9000 by positivity)]

lemma Model.tail_error : avg s (fun x => |D.R x|) ≤ exp (-(b^24)) := by
  apply D.error.trans
  rw [level,exp_neg,one_div]
  exact inv_anti₀ (exp_pos _) (by linarith only [exp_pos (b^24)])

lemma scalar_error (hb : 100 ≤ b) : rate b + 1/(2*level b) ≤ exp (-(b^4)) := by
  have he : 1/(2*level b) ≤ exp (-(b^24)) := by
    rw [level,exp_neg,one_div]
    exact inv_anti₀ (exp_pos _) (by linarith only [exp_pos (b^24)])
  exact (add_le_add_right he (rate b)).trans (sum_errors hb (by decide : 4 < 9000) (by decide))

lemma tail_bill (hb : 100 ≤ b) {w : ℝ} (hw : w ≤ b) {e : ℝ} (he : e ≤ exp (-(b^10000))) :
    exp (w*b)*(exp (b^23)*exp (-(b^24)) + exp (b^9001)*e) ≤ exp (-(b^4)) := by
  have hm : exp (w*b) ≤ exp (b^2) := by
    rw [exp_le_exp,sq]
    exact mul_le_mul_of_nonneg_right hw (by linarith only [hb])
  have hx : exp (b^23)*exp (-(b^24)) + exp (b^9001)*e ≤ exp (-(b^6)) :=
    (add_le_add (pay hb (by decide : 23 < 24) (by decide : 7 < 24))
      ((mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
        (pay hb (by decide) (by decide : 7 < 10000)))).trans
      (sum_errors hb (by decide) (by decide))
  exact ((mul_le_mul_of_nonneg_left hx (exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right hm (exp_pos _).le)).trans (pay hb (by decide) (by decide))

end DP
end FourTerm
