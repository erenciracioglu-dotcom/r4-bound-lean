module

public import FourTermBound.DVAdjustScalar
public import FourTermBound.DVDEWindow

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DE.Branch
namespace DF
variable {I J : Box} {n m d k N D q : ℕ} {a b c u : ℝ}
  {V : Progressions I.n} {o p : Pt I.n} {F : Test d k} {g : Orbit I.n d k}

open DI DI.Sample
attribute [local irreducible] npowRec


def refScale (b : ℝ) := b^70000
def tolerance (b : ℝ) := exp (-(20*scalarCost b))

variable (hb : 100 ≤ b)
include hb

lemma base : 100000000 ≤ refScale b := by
  apply le_trans _ (pow_le_pow_right₀ (a:=b) (by linarith only [hb])
    (by decide : (4:ℕ) ≤ 70000))
  exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hb 4)

lemma data_scale : b ≤ refScale b := le_self_pow₀ (by linarith only [hb]) (by decide)

lemma cost_low : b^200000 ≤ scalarCost b := by
  unfold scalarCost
  linarith only [grows hb,hb]

lemma query_room : b^10000 * (scalarCost b)^2 ≤ refScale b^6 := by
  have hp : 0 ≤ scalarCost b := by linarith only [hb,cost_grows hb]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (scalar_power hb) 2)
    (by positivity : 0 ≤ b^10000)).trans
  rw [refScale,← pow_mul,← pow_add,← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

lemma box_room : refScale b^10 + 2*refScale b^34 ≤ (scalarCost b)^15 := by
  apply le_trans _ (pow_le_pow_left₀ (by positivity) (cost_low hb) 15)
  have h := base hb
  have he : refScale b^10 + 2*refScale b^34 ≤ refScale b^35 := by
    linarith only [room h (by decide : 10 < 34),room h (by decide : 34 < 35),
      basic h (by decide : 0 < 10),h]
  apply he.trans
  rw [refScale,← pow_mul,← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

lemma side_room : refScale b^35 + refScale b^10 ≤ b^5000000 := by
  have h := base hb
  have he : refScale b^35 + refScale b^10 ≤ refScale b^36 := by
    linarith only [room h (by decide : 10 < 35),room h (by decide : 35 < 36),
      basic h (by decide : 0 < 10),h]
  apply he.trans
  rw [refScale,← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)

lemma error_room : 12*exp (-(refScale b^4)) ≤ tolerance b := by
  have ht : scalarCost b ≤ refScale b^3 := by
    apply (scalar_power hb).trans
    rw [refScale,← pow_mul]
    exact pow_le_pow_right₀ (by linarith only [hb]) (by decide)
  have h := base hb
  apply (mul_le_mul_of_nonneg_right
    (show 12 ≤ exp 12 by linarith only [add_one_le_exp 12]) (exp_pos _).le).trans
  rw [← exp_add,tolerance,exp_le_exp]
  linarith only [ht,room h (by decide : 3 < 4),basic h (by decide : 0 < 3),h]

lemma slice_error (hu : exp (-scalarCost b) ≤ u) :
    exp (-(scalarCost b ^ 15)) ≤ u*tolerance b := by
  have h := cost_grows hb
  have hp := pow_le_pow_right₀ (show 1 ≤ scalarCost b by linarith only [hb,h])
    (by decide : (2:ℕ) ≤ 15)
  apply le_trans _ (mul_le_mul_of_nonneg_right hu (show 0 ≤ tolerance b from (exp_pos _).le))
  rw [tolerance,← exp_add,exp_le_exp]
  nlinarith only [h,hb,hp]

end DF
end FourTerm
