module

public import FourTermBound.DVSimpleInputs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover


variable {g : Orbit I.n A.d A.k} {S : Progressions J.n} {w : Pt I.n → ℝ} {u : ℝ}

lemma scalar_power (hb : 100 ≤ b) : scalarCost b ≤ b^200001 := by
  exact (mul_le_mul_of_nonneg_right (by linarith only [hb] : 2 ≤ b)
    (pow_nonneg (by linarith only [hb] : 0 ≤ b) 200000)).trans_eq
    (pow_succ' b 200000).symm

lemma scalar_threshold (hb : 100 ≤ b) : scalarCost b ^ 23 ≤ b^5000000 := by
  have hh : 1 ≤ b := by linarith only [hb]
  have hp : 0 ≤ scalarCost b := (zero_le_one.trans hh).trans (cost_grows hb)
  apply (pow_le_pow_left₀ hp (scalar_power hb) _).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ hh (by decide)

lemma scalar_fee (hb : 100 ≤ b) : scalarCost b ^ 15 ≤ b^5000000 := by
  have hh : 1 ≤ scalarCost b :=
    (show 1 ≤ b by linarith only [hb]).trans (cost_grows hb)
  exact (pow_le_pow_right₀ hh (by decide : (15:ℕ) ≤ 23)).trans (scalar_threshold hb)

lemma span_gap (hb : 100 ≤ b) : 2*exp (-scalarCost b) ≤ exp (-(b^200000)) := by
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp (b^200000) by
    linarith only [hb,grows hb,add_one_le_exp (b^200000)]) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp,scalarCost]
  linarith

lemma stronger (hb : 100 ≤ b) : exp (-scalarCost b) < exp (-b)/2 := by
  rw [lt_div_iff₀ (by norm_num),mul_comm]
  apply lt_of_lt_of_le (mul_lt_mul_of_pos_right (show 2 < exp (b^200000) by
    linarith only [hb,grows hb,add_one_le_exp (b^200000)]) (exp_pos _))
  rw [← exp_add,exp_le_exp,scalarCost]
  linarith only [grows hb]

end DI.Sample
end FourTerm
