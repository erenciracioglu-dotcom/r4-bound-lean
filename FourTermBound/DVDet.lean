module

public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import FourTermBound.DVDK
public import FourTermBound.DVTent

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Matrix

abbrev Rows (d : ℕ) := Matrix (Fin d) (Fin d) ℤ
variable {d : ℕ} {A : Rows d} {R : ℝ}

lemma bounded_det (h : ∀ i, smallRow (A i) R) :
    |(A.det:ℝ)| ≤ (d.factorial:ℝ) * R^d := by
  simp only [Matrix.det_apply',Int.cast_sum,Int.cast_mul,Int.cast_prod,Int.cast_id]
  apply le_trans (abs_sum_le_sum_abs _ _)
  have he (σ : Equiv.Perm (Fin d)) :
      |((↑(Equiv.Perm.sign σ):ℤ):ℝ) * ∏ i, (A (σ i) i:ℝ)| ≤ R^d := by
    have hu : |((↑(Equiv.Perm.sign σ):ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h]
    rw [abs_mul,hu,one_mul,abs_prod]
    simpa only [prod_const,card_univ,Fintype.card_fin] using
      Smoothing.prod_mono univ (fun i => |(A (σ i) i:ℝ)|) (fun _ => R)
        (fun _ => abs_nonneg _) (fun i => h (σ i) i)
  simpa only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_perm,Fintype.card_fin]
    using sum_le_sum (s:=univ) (fun σ _ => he σ)

lemma det_cost {k : ℝ} (hk : 0 ≤ k) (hd : (d:ℝ) ≤ k)
    (h : ∀ i, smallRow (A i) (exp k)) :
    |(A.det:ℝ)| ≤ exp (2*k^2) := by
  apply (bounded_det h).trans
  have hf : (d.factorial:ℝ) ≤ (exp k)^d :=
    (show (d.factorial:ℝ) ≤ (d:ℝ)^d by exact_mod_cast Nat.factorial_le_pow _).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith only [hd,add_one_le_exp k]) d)
  apply le_trans (mul_le_mul_of_nonneg_right hf (by positivity))
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hd hk]

lemma adj_cost {k : ℝ} (hk : 0 ≤ k) (hd : (d:ℝ) ≤ k)
    (h : ∀ i, smallRow (A i) (exp k)) (i j : Fin d) :
    |(A.adjugate i j:ℝ)| ≤ exp (2*k^2) := by
  rw [adjugate_apply]
  apply det_cost hk hd
  intro l m
  rw [updateRow_apply]
  split
  · rw [Pi.single_apply]
    split
    · simpa only [Int.cast_one,abs_one] using one_le_exp_iff.mpr hk
    · simpa only [Int.cast_zero,abs_zero] using (exp_pos k).le
  · exact h l m

lemma cramer_row (A : Rows d) (b : Pt d) (z : Fin d → ℝ) :
    ∑ i, ((A.updateRow i b).det:ℝ) * rowValue (A i) z = A.det * rowValue b z := by
  have hc (j : Fin d) :
      ∑ i, ((A.updateRow i b).det:ℝ) * A i j = (A.det:ℝ) * b j := by
    have he := congrFun (mulVec_cramer Aᵀ b) j
    simp only [mulVec,dotProduct,transpose_apply,cramer_transpose_apply,det_transpose,
      Pi.smul_apply,smul_eq_mul] at he
    simp_rw [mul_comm ((A.updateRow _ b).det:ℝ)]
    exact_mod_cast he
  simp only [rowValue,mul_sum,← mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by rw [← sum_mul,hc]

lemma adj_column (A : Rows d) (i j : Fin d) :
    rowValue (A j) (fun r => A.adjugate r i) = if j = i then (A.det:ℝ) else 0 := by
  have he := congrArg (fun M : Rows d => M j i) (Matrix.mul_adjugate A)
  change (A * A.adjugate) j i = (A.det • (1 : Rows d)) j i at he
  rw [Matrix.mul_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply,mul_ite,mul_one,mul_zero] at he
  simp only [rowValue]
  split <;> rename_i h
  · rw [ite_eq_left h] at he
    exact_mod_cast he
  · rw [ite_eq_right h] at he
    exact_mod_cast he

end DK
end FourTerm
