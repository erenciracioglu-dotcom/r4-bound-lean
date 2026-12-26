module

public import FourTermBound.DVDGScale
public import FourTermBound.DVDGBoxTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample
namespace DG
variable {n m p d N D k u l : ℕ} {I J : Box} {b R : ℝ}




namespace Cubes
attribute [local irreducible] npowRec

lemma gap (hb : 100 ≤ b) (h : n < m) : 100*b^n ≤ b^m := by
  apply le_trans _ (pow_le_pow_right₀ (by linarith only [hb] : 1 ≤ b) h)
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right hb (by positivity)

lemma scale_one (hb : 100 ≤ b) :
    exp (-(b^35/2)) + exp (-(b^38))*exp (10*b*b^35) ≤ (exp (-(b^34)))^2 := by
  rw [sq,← exp_add,← exp_add]
  have hu : 1 ≤ b^34 := one_le_pow₀ (by linarith only [hb])
  have ht := gap hb (by decide : 34 < 35)
  have he := boost hb (by decide : 35+3 ≤ 38)
  have hf : b^35 ≤ b*b^35 := le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  apply two_terms <;> linarith only [hu,ht,he,hf]

lemma scale_two (hb : 100 ≤ b) {x : ℝ} (hx : x ≤ exp (-(b^40))) :
    exp (-(b^31/2)) + exp (10*b*b^31)*exp (-(b^34)) + x*((exp (-(b^38)))^4)⁻¹
      ≤ exp (-(b^30)) := by
  have hu : 1 ≤ b^30 := one_le_pow₀ (by linarith only [hb])
  have ht := gap hb (by decide : 30 < 31)
  have he := boost hb (by decide : 31+3 ≤ 34)
  have hf : b^31 ≤ b*b^31 := le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  have ha := gap hb (by decide : 38 < 40)
  have hc := gap hb (by decide : 31 < 38)
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (by positivity :
    0 ≤ ((exp (-(b^38)))^4)⁻¹))).trans
  rw [← exp_add,← exp_nat_mul,← exp_neg,← exp_add,Nat.cast_ofNat]
  apply le_trans _ (two_terms (x:=-(2*b^30)) (y:=-(2*b^30))
    (by linarith only [hu]) (by linarith only [hu]))
  exact add_le_add (two_terms (by linarith only [hu,ht]) (by linarith only [hu,ht,he,hf]))
    (exp_monotone (by linarith only [hu,ht,ha,hc]))

lemma scale_three (hb : 100 ≤ b) (hd : (n:ℝ) ≤ b) {x : ℝ} (hx : x ≤ exp (-(b^30))) :
    (4:ℝ)^n*(exp (-(b^28/2)) + exp (10*b*b^28)*x) ≤ exp (-(b^27)) := by
  have h₁ := gap hb (by decide : 27 < 28)
  have h₂ := gap hb (by decide : 29 < 30)
  have h₃ := gap hb (by decide : 28 < 29)
  have h₄ : b ≤ b^27 := le_self_pow₀ (by linarith only [hb]) (by decide)
  apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hx (exp_pos (10*b*b^28)).le)) (by positivity : 0 ≤ (4:ℝ)^n)).trans
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
    (by linarith only [add_one_le_exp 3] : 4 ≤ exp 3) n) (by positivity)).trans
  rw [← exp_nat_mul,mul_add,← exp_add,← exp_add,← exp_add,
    mul_assoc 10 b,← pow_succ' b 28,show 28+1=(29:ℕ) from rfl]
  apply two_terms <;> linarith only [hb,hd,h₁,h₂,h₃,h₄]

lemma price (hb : 100 ≤ b) {x : ℝ} (hx : x ≤ exp (-(b^27))) :
    fee (exp (-(b^21))) (exp (b^24)) (exp (-(b^25))) x ≤ (exp (-(b^19)))^2 := by
  have h₁ := gap hb (by decide : 19 < 21)
  have h₂ := gap hb (by decide : 21 < 24)
  have h₃ := gap hb (by decide : 24 < 25)
  have h₄ := gap hb (by decide : 25 < 27)
  have h₀ : 1 ≤ b^19 := one_le_pow₀ (by linarith only [hb])
  unfold fee
  apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hx
      (by positivity : 0 ≤ (exp (-(b^25)))⁻¹))) (exp_pos (b^24)).le)).trans
  rw [← exp_neg,neg_neg,sq,← exp_add,← exp_add,mul_add,← exp_add,← exp_add]
  apply le_trans _ (two_terms (x:=-(b^21)) (y:=-(b^21))
    (by linarith only [h₀,h₁]) (by linarith only [h₀,h₁]))
  apply add_le_add le_rfl
  apply two_terms <;> linarith only [h₀,h₁,h₂,h₃,h₄]

end Cubes

end DG
end FourTerm
