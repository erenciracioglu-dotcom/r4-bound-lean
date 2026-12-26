module

public import FourTermBound.DVSampleRanges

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



def cutoff (b : ℝ) := exp (-(b^15000))
def first (b : ℝ) := b^13000
def nextLevel (b : ℝ) := b^11000
def tol (b : ℝ) := exp (-(b^12000))

lemma boost (hb : 100 ≤ b) (h : n+3 ≤ m) :
    1000*b*b^n ≤ b^m := by
  have hp : 1 ≤ b := by linarith only [hb]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by nlinarith only [hb] : 1000 ≤ b^2) (by positivity : 0 ≤ b))
    (by positivity : 0 ≤ b^n)).trans
  rw [← pow_succ,← pow_add]
  exact pow_le_pow_right₀ hp (by omega)

lemma factor (hb : 100 ≤ b) (h : n+3 ≤ m) : 100*b^n ≤ b^m :=
  (mul_le_mul_of_nonneg_right
    (by linarith only [hb] : 100 ≤ 1000*b) (by positivity : 0 ≤ b^n)).trans (boost hb h)

lemma two_terms {x y r : ℝ} (hx : 1+x ≤ r) (hy : 1+y ≤ r) : exp x + exp y ≤ exp r := by
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos (r-1)).le |>.trans
      (show exp 1 * exp (r-1) ≤ exp r by rw [← exp_add,exp_le_exp];linarith))
  rw [two_mul]
  apply add_le_add <;> rw [exp_le_exp] <;> linarith only [hx,hy]

lemma tolerance (hb : 100 ≤ b) :
    exp (-(first b/2)) + cutoff b * exp (10*b*first b) ≤ (tol b)^2 := by
  unfold first cutoff tol
  rw [sq,← exp_add,← exp_add]
  have ht : 1 ≤ b^12000 := one_le_pow₀ (by linarith only [hb])
  have hu := factor hb (show 12000+3 ≤ 13000 by decide)
  have hs := boost hb (show 13000+3 ≤ 15000 by decide)
  have hr : b^13000 ≤ b*b^13000 := le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  apply two_terms <;> linarith only [ht,hu,hs,hr]

lemma margin (hb : 100 ≤ b) (hd : (n:ℝ) ≤ b) :
    (4:ℝ)^n*(exp (-(nextLevel b/2)) + exp (10*b*nextLevel b)*tol b) ≤
      (exp (-(b^10000)))^2 := by
  have ht : b ≤ b^10000 := le_self_pow₀ (by linarith only [hb]) (by decide)
  have hu := factor hb (show 10000+3 ≤ 11000 by decide)
  have hs := boost hb (show 11000+3 ≤ 12000 by decide)
  have hr : b^11000 ≤ b*b^11000 := le_mul_of_one_le_left (by positivity) (by linarith only [hb])
  apply (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 4)
      (by linarith only [add_one_le_exp 3] : 4 ≤ exp 3) n)
    (by unfold tol; positivity)).trans
  unfold nextLevel tol
  rw [sq,← exp_nat_mul,mul_add,← exp_add,← exp_add,← exp_add,← exp_add]
  apply two_terms <;> linarith only [ht,hu,hs,hr,hd,hb]

lemma truncation_size (hb : 100 ≤ b) :
    2 ≤ exp (b^180000)*(cutoff b)^2 := by
  unfold cutoff
  rw [sq,← exp_add,← exp_add]
  have he := factor hb (show 15000+3 ≤ 180000 by decide)
  have ht : 1 ≤ b^15000 := one_le_pow₀ (by linarith only [hb])
  linarith only [he,ht,add_one_le_exp (b^180000 + (-(b^15000) + -(b^15000)))]

end DG
end FourTerm
