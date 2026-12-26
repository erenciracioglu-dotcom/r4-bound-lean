module

public import FourTermBound.DVCZProduct
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace CZ
open ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize ShiftRoth.Pair.Optimize.Levels
set_option exponentiation.threshold 4096
variable {G : Type} [Fintype G] [AddCommGroup G]
variable {Γ Λ : Finset (CharG G)} {a L b r u : ℝ}
variable {A C U P : Finset G}

variable {n m : ℕ} {δ : ℝ}

variable {x y : Fin m → G}

omit [Fintype G] in
lemma copies_smooth (A U : Finset G) (x : Fin m → G) :
    smooth (mass (copies A m)) (copies U m) x = ∏ i, smooth (mass A) U (x i) := by
  simp only [Optimize.smooth,copies_mass,Pi.add_apply]
  exact copies_avg U (fun i y => mass A (x i+y))

lemma copies_squares (A U : Finset G) (b : ℝ) (m : ℕ) :
    b^m * ∑ x, smooth (mass (copies A m)) (copies U m) x ^ 2 =
    (b * ∑ x, smooth (mass A) U x ^ 2)^m := by
  simp only [copies_smooth,← prod_pow]
  have he := Fintype.prod_sum (κ:=fun _ : Fin m => G)
    (fun _ y => smooth (mass A) U y ^ 2)
  rw [prod_const,card_univ,Fintype.card_fin] at he
  rw [← he,mul_pow]

def Lifted (A V : Finset G) (b s : ℝ) (m : ℕ) :=
  (1+1/(200*m) ≤ b * ∑ x, smooth (mass A) V x ^ 2) ∧
  ∃ x, exp (s/(100*m)) ≤ b*smooth (mass A) V x

lemma root_cost (s : ℝ) (hm : 0 < m) :
    exp (s/(100*m))^m = exp (s/100) := by
  rw [← exp_nat_mul]
  congr 1
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  field_simp

lemma Both.lift_down (h : Both (copies A m) (copies U m) (b^m) r)
    (hb : 0 < b) (hm : 0 < m) : Lifted A U b r m := by
  obtain ⟨hh,x,hx⟩ := h
  constructor
  · rw [copies_squares] at hh
    apply le_trans (show 1+1/(200*(m:ℝ)) ≤ exp (1/(200*m)) by
      linarith only [add_one_le_exp (1/(200*(m:ℝ)))])
    apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
    rw [← exp_nat_mul,show (m:ℝ)*(1/(200*m)) = 1/200 by
      have hp : 0 < (m:ℝ) := by exact_mod_cast hm
      field_simp]
    exact (exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
      (le_trans (by norm_num) hh)
  rw [copies_smooth] at hx
  by_contra! he
  have h₁ : b^m*(∏ i, smooth (mass A) U (x i)) ≤ exp (r/(100*m))^m := by
    have ht : (∏ i, b*smooth (mass A) U (x i)) ≤ ∏ _i : Fin m, exp (r/(100*m)) := by
      apply Finset.prod_le_prod₀
      all_goals
        intro i _
        first | exact (he (x i)).le
              | exact mul_nonneg hb.le (ShiftRoth.avg_nonneg fun y _ => mass_nn A (x i+y))
    simpa only [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin] using ht
  rw [root_cost r hm] at h₁
  linarith only [hx,h₁,exp_pos (r/100)]

end CZ
end FourTerm
