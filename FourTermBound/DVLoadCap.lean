module

public import FourTermBound.DVLinearAxis

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
variable {n a l : ℕ} {x : ℝ} {S : Vec a}

lemma axis_exp {j : ℕ} (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x)
    (hA : ∀ i, S i ≤ exp (x^j)) (hs : ∀ i, 0 < S i) :
    massFactor S ≤ exp (x^(j+1)) := by
  unfold massFactor
  apply le_trans (Smoothing.prod_mono univ S (fun _ => exp (x^j)) (fun i => (hs i).le) hA)
  rw [prod_const,card_univ,Fintype.card_fin,← exp_nat_mul,pow_succ',exp_le_exp]
  exact mul_le_mul_of_nonneg_right ha (pow_nonneg (by linarith only [hx]) _)

namespace Blocks
variable (R : Blocks n a l) (V : Progressions n)

lemma load_ratio (z : Pt a) :
    R.loads V S z = massFactor S * ((V.support.filter fun u => R.products u = z).card:ℝ) /
      V.support.card := by
  rw [loads,observe,avg,← sum_filter,sum_const,nsmul_eq_mul,mul_one,mul_div_assoc]

theorem load_cap (z : Pt a) (hs : ∀ i, 0 < S i)
    (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x) {j : ℕ}
    (h : ∀ i, S i * exp (-(x^j)) ≤ V.len (R.r i)) :
    R.loads V S z ≤ exp (x^(j+1)) := by
  have hpos : 0 < (V.support.card:ℝ) := by exact_mod_cast card_pos.mpr V.present
  have h₁ (i : Fin a) : S i / (V.len (R.r i):ℝ) ≤ exp (x^j) := by
    apply (div_le_iff₀ (by exact_mod_cast V.nonempty _)).mpr
    have he := h i
    rw [exp_neg,← div_eq_mul_inv] at he
    rw [mul_comm]
    exact (div_le_iff₀ (exp_pos _)).mp he
  have hp (i : Fin a) : (0:ℝ) < V.len (R.r i) := by exact_mod_cast V.nonempty _
  have h₂ := axis_exp (S:=fun i => S i / V.len (R.r i)) hx ha h₁
    (fun i => div_pos (hs i) (hp i))
  rw [massFactor,prod_div_distrib,div_le_iff₀ (prod_pos (fun i _ => hp i))] at h₂
  rw [load_ratio,div_le_iff₀ hpos]
  apply le_trans (mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg _))
  rw [mul_assoc,mul_comm (∏ i, (V.len (R.r i):ℝ))]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  exact_mod_cast R.slice_count V z

end Blocks
end FourTerm
