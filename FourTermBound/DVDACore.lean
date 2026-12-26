module

public import FourTermBound.DVDALayers
public import FourTermBound.DVDAVerticalPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DG.Derivatives
open Pairing
variable {G : Type} [AddCommGroup G] [Fintype G]
  {C : Pairing G} {f : G → ℂ} {x y z : G × G} {A : Finset (G × G)} {t ε r b : ℝ}

open scoped Pointwise

variable {U S : Finset (G × G)} {k : ℕ}

lemma small_threshold (ht : 100 ≤ t) : exp (-t) ≤ 1/100 := by
  rw [exp_neg,← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith only [ht,add_one_le_exp t])

lemma lower_threshold (ht : 100 ≤ t) : exp (-3*t) ≤ exp (-t)^2/8 := by
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 8)]
  have he : 8 ≤ exp t := by linarith only [ht,add_one_le_exp t]
  apply (mul_le_mul_of_nonneg_left he (exp_pos _).le).trans
  rw [← exp_add,sq,← exp_add,show -3*t+t = -t + -t by ring]

lemma Network.fee (h : Network C f r A) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hr : exp (-3*t) ≤ r) :
    (A.card:ℝ) ≤ exp (3*t) * Fintype.card G := by
  have hh : exp (-3*t)*A.card ≤ Fintype.card G :=
    (mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg _)).trans (projected hf h.active |>.trans
      (Nat.cast_le.mpr (card_le_univ _)))
  rw [neg_mul,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  exact hh

lemma Network.projection (h : Network C f r A) (hf : ∀ x, ‖f x‖ ≤ 1)
    (ht : 100 ≤ t) (hr : exp (-3*t) ≤ r) :
    ∃ U ⊆ A, U.Nonempty ∧ (Fintype.card G:ℝ) ≤ exp (31000*t)*U.card ∧
      vertical U = ∅ := by
  obtain ⟨U,hs,hn,hu,hv⟩ := iterate C h.nonempty (rounds t)
  have he := hv.trans_lt (remove_all ht (h.directions hf hr))
  have hz : (vertical U).card < 1 := by exact_mod_cast he
  refine ⟨U,hs,hn,?_,card_eq_zero.mp (by omega)⟩
  have hl := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hr 3)
    (Nat.cast_nonneg _)).trans (h.size.trans hu)
  rw [← exp_nat_mul,show ((3:ℕ):ℝ)*(-3*t) = -(9*t) by norm_num;ring,exp_neg,
    inv_mul_le_iff₀ (exp_pos _)] at hl
  apply hl.trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply (mul_le_mul_of_nonneg_left (cut_cost ht) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [ht]

lemma Network.rate (h : Network C f r A) (hf : ∀ x, ‖f x‖ ≤ 1) (ht : 100 ≤ t)
    (hr : exp (-3*t) ≤ r) (hk : k ≤ 10) :
    ((r^18)⁻¹)^k*A.card ≤ exp (600*t) * Fintype.card G := by
  have hp : r⁻¹ ≤ exp (3*t) := by
    rw [neg_mul,exp_neg] at hr
    exact inv_le_of_inv_le₀ (exp_pos _) hr
  rw [← inv_pow,← pow_mul]
  apply (mul_le_mul (pow_le_pow_left₀ (inv_nonneg.mpr h.positive.le) hp _)
    (h.fee hf hr) (Nat.cast_nonneg _) (by positivity)).trans
  rw [← exp_nat_mul,← mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [exp_le_exp,Nat.cast_mul,Nat.cast_ofNat]
  have hn : (k:ℝ) ≤ 10 := by exact_mod_cast hk
  linarith only [ht,mul_le_mul_of_nonneg_right hn (show 0 ≤ t by linarith only [ht])]

end DG.Derivatives
end FourTerm
