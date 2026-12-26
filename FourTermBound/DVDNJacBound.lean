module

public import FourTermBound.DVDNVerified

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {A : RealSquare n} {X Y : Draw n}

lemma det_bound {r : ℝ} (hr : 0 ≤ r) (hA : ∀ i, ∑ j, |A i j| ≤ r) :
    |A.det| ≤ (n:ℝ)^n*r^n := by
  have h (s : Equiv.Perm (Fin n)) :
      |((s.sign:ℤ):ℝ) * ∏ i, A (s i) i| ≤ r^n := by
    have he : |((s.sign:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or s.sign with hh|hh <;> rw [hh] <;> norm_num
    rw [abs_mul,he,one_mul,abs_prod]
    have hi (i : Fin n) (_ : i ∈ univ) : |A (s i) i| ≤ r :=
      (single_le_sum (f:=fun j => |A (s i) j|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans
        (hA _)
    simpa using prod_le_prod₀ (fun i _ => abs_nonneg (A (s i) i)) hi
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun s _ => h s).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm,Fintype.card_fin]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hr _)
  exact_mod_cast Nat.factorial_le_pow n

lemma jac_cost {x : ℝ} (hb : 100 ≤ x) (hn : (n:ℝ) ≤ x) :
    (n:ℝ)^n*exp (x^11)^n ≤ exp (x^13) := by
  have hu : 1 ≤ x := by linarith only [hb]
  have hh : (n:ℝ) ≤ exp (x) := by linarith only [hn,add_one_le_exp (x)]
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hh n)
    (by positivity : 0 ≤ exp (x^11)^n)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  have h₁ : (n:ℝ)*x ≤ x^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right hn (by linarith only [hb])
  have h₂ : (n:ℝ)*x^11 ≤ x^12 := by
    rw [show (12:ℕ) = 11+1 by rfl,pow_succ,mul_comm (n:ℝ)]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  linarith only [h₁,h₂,power_step hb (by decide : 12 < 13),
    pow_le_pow_right₀ hu (by decide : 2 ≤ 12),one_le_pow₀ hu (n:=12)]

end DN
end FourTerm
