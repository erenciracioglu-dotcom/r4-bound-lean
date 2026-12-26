module

public import FourTermBound.DVQuadraticSampling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {I J : Box} {n m d k D N : ℕ} {b L r ε δ η : ℝ} {U : Fin I.n → ℕ}
  {P : DI.Sample.Path n J.n} {w : Pt n → ℝ} {F : Test d k}
  {a : Pt J.n → ℂ} {R : Rule (DI.Sample.Path n J.n)}

lemma double_exp {x y z : ℝ} (hx : x+2 ≤ y) (hz : x+2 ≤ z) :
    exp (-y) + exp (-z) < exp (-x) := by
  apply lt_of_le_of_lt (add_le_add (exp_monotone (neg_le_neg hx))
    (exp_monotone (neg_le_neg hz)))
  rw [← mul_two]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_left
    (by linarith only [add_one_le_exp 2] : 2 < exp 2) (exp_pos _))
  rw [← exp_add,exp_le_exp]
  linarith

lemma power_room (hb : 100 ≤ b) {i j : ℕ} (h : i < j) : 100*b^i ≤ b^j := by
  apply le_trans _ (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma first_room (hb : 100 ≤ b) :
    exp (-(b^15)) + exp (b^289)*exp (-(2*b^289)) < Signal.cutoff b := by
  rw [← exp_add,show b^289+ -(2*b^289) = -(b^289) by ring]
  have he : b ≤ b^14 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have ht : b^14+2 ≤ b^15 := by linarith only [hb,he,power_room hb (by decide : 14 < 15)]
  exact double_exp ht (ht.trans (pow_le_pow_right₀ (by linarith only [hb]) (by decide)))

lemma second_room (hb : 100 ≤ b) :
    exp (-(b^290)) + exp (20*b^290)*exp (-(b^291)) < exp (-(2*b^289)) := by
  rw [← exp_add,show 20*b^290+ -(b^291) = -(b^291-20*b^290) by ring]
  have he : b ≤ b^289 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have ht : 2*b^289+2 ≤ b^290 := by
    linarith only [hb,he,power_room hb (by decide : 289 < 290)]
  exact double_exp ht (by linarith only [ht,hb,he,power_room hb (by decide : 290 < 291)])

lemma tail_room (hb : 100 ≤ b) :
    exp (-(b^16)+b^15) + exp (-(b^1000)) < exp (-b) := by
  rw [show -(b^16)+b^15 = -(b^16-b^15) by ring]
  have he : b ≤ b^15 := le_self_pow₀ (by linarith only [hb]) (by decide)
  apply double_exp
  · linarith only [hb,he,power_room hb (by decide : 15 < 16)]
  apply le_trans _ (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) (by decide : 16 ≤ 1000))
  linarith only [hb,he,power_room hb (by decide : 15 < 16)]

end DG
end FourTerm
