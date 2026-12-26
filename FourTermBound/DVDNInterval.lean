module

public import FourTermBound.DVDNJacBound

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

variable {u : Fin n → ℝ}

def stretch (A : RealSquare n) (u : Fin n → ℝ) := A * Matrix.diagonal u

lemma stretch_inv (hu : ∀ j, 0 < u j) :
    (stretch A u)⁻¹ = Matrix.diagonal (fun j => (u j)⁻¹) * A⁻¹ := by
  rw [stretch,Matrix.mul_inv_rev]
  congr 1
  apply Matrix.inv_eq_right_inv
  rw [Matrix.diagonal_mul_diagonal]
  simp_rw [fun i => mul_inv_cancel₀ (hu i).ne']
  exact Matrix.diagonal_one

theorem Narrow.stretch_det (h : Narrow τ A) (ht : 0 < τ) (hu : ∀ j, 0 < u j) :
    (stretch A u).det ≠ 0 := by
  rw [stretch,Matrix.det_mul,Matrix.det_diagonal]
  exact mul_ne_zero (h.det ht) (prod_ne_zero_iff.mpr fun i _ => (hu i).ne')

lemma Narrow.stretch_small (h : Narrow τ A) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hu : ∀ j, 0 < u j) (h' : ∀ j, u j ≤ 2) (i j : Fin n) :
    |stretch A u i j| ≤ 2 := by
  have hw := (single_le_sum (f:=fun l => |A i l|) (fun _ _ => abs_nonneg _) (mem_univ j)).trans
    (h.row ht i)
  rw [stretch,Matrix.mul_diagonal,abs_mul,abs_of_pos (hu j)]
  exact (mul_le_mul_of_nonneg_left (h' j) (abs_nonneg _)).trans (by linarith only [hw,ht'])

lemma inv_cost {b : ℝ} (hb : 100 ≤ b) : exp b * (8/tau b) ≤ exp (b^11) := by
  have h : 8 ≤ exp 8 := by linarith only [add_one_le_exp 8]
  have hu : 1 ≤ b := by linarith only [hb]
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h
    (exp_pos (-(b^10))).le) (exp_pos b).le).trans
  rw [← exp_sub,← exp_add,exp_le_exp]
  linarith only [hb,power_step hb (by decide : 10 < 11),
    le_self_pow₀ hu (by decide : (10:ℕ) ≠ 0)]

theorem Narrow.stretch_row {b : ℝ} (h : Narrow (tau b) A) (hb : 100 ≤ b)
    (hu : ∀ j, exp (-b) ≤ u j) (i : Fin n) :
    ∑ j, |(stretch A u)⁻¹ i j| ≤ exp (b^11) := by
  have hp (j) := (exp_pos _).trans_le (hu j)
  simp_rw [stretch_inv hp,Matrix.diagonal_mul,abs_mul,abs_of_pos (inv_pos.mpr (hp _))]
  rw [← mul_sum]
  have hi := inv_anti₀ (exp_pos _) (hu i)
  rw [exp_neg,inv_inv] at hi
  exact (mul_le_mul hi (h.inverse (exp_pos _) i)
    (sum_nonneg fun _ _ => abs_nonneg _) (exp_pos _).le).trans (inv_cost hb)

end DN
end FourTerm
