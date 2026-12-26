module

public import Mathlib.Data.Nat.Factorization.Induction
public import FourTermBound.DVPlanJoin
public import FourTermBound.DVGatePay

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


namespace DQ
variable {x : ℝ} {p q r : ℕ}

def fracCost (n : ℕ) : ℝ := 32/((n:ℝ)+1)
def fee (x : ℝ) (p : ℕ) := fracCost p - fracCost (p+1) +
  if (p:ℝ) ≤ x^120 then x^10 else 0

lemma frac_diff (p : ℕ) : fracCost p - fracCost (p+1) = 32/(((p:ℝ)+1)*(p+2)) := by
  rw [fracCost,fracCost,Nat.cast_add,Nat.cast_one,add_assoc,show (1:ℝ)+1=2 by norm_num]
  field_simp
  ring

lemma small_fee (h : (p:ℝ) ≤ x^120) : x^10 ≤ fee x p := by
  rw [fee,ite_eq_left h,frac_diff]
  exact le_add_of_nonneg_left (by positivity)

lemma fee_lower (hp : p.Prime) (x : ℝ) : 4 / (p:ℝ)^2 ≤ fee x p := by
  have h : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  rw [fee,frac_diff]
  apply le_add_of_le_of_nonneg
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · split <;> positivity

lemma total_frac (s : Finset ℕ) : ∑ p ∈ s, (fracCost p - fracCost (p+1)) ≤ 32 := by
  let N := s.sup id + 1
  have hs : s ⊆ range N := fun v hv => mem_range.mpr
    (Nat.lt_succ_of_le (show v ≤ s.sup id from le_sup (f:=id) hv))
  apply (sum_le_sum_of_subset_of_nonneg hs (fun p _ _ => by rw [frac_diff]; positivity)).trans
  have he := sum_range_sub (fun i => -fracCost i) N
  simp only [neg_sub_neg] at he
  rw [he]
  exact (sub_le_self _ (by unfold fracCost; positivity)).trans (by norm_num [fracCost])

lemma total_fee (s : Finset ℕ) (hx : 100 ≤ x) :
    ∑ p ∈ s, fee x p ≤ x^131 := by
  have hs : (s.filter (fun p : ℕ => (p:ℝ) ≤ x^120)) ⊆ range (⌊x^120⌋₊+1) := by
    intro p hp
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor (mem_filter.mp hp).2))
  have hc := card_le_card hs
  rw [card_range] at hc
  have hr : ((s.filter (fun p : ℕ => (p:ℝ) ≤ x^120)).card:ℝ) ≤ x^120+1 := by
    apply (Nat.cast_le.mpr hc).trans
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  unfold fee
  rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]
  apply (add_le_add (total_frac s) (mul_le_mul_of_nonneg_right hr (by positivity))).trans
  rw [add_mul,one_mul,← pow_add]
  change (32:ℝ) + (x^130 + x^10) ≤ x^131
  have h₀ : 1 ≤ x := by linarith only [hx]
  linarith only [power_step hx (by decide : 130 < 131),one_le_pow₀ h₀ (n:=130),
    pow_le_pow_right₀ h₀ (by decide : 10 ≤ 130)]

end DQ
end FourTerm
