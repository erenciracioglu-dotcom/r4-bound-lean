module

public import FourTermBound.DVProgRatios

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Progression
open Mesh
variable {d n : ℕ} {I : Box} {b r s : ℝ}
  {V : Matrix (Fin d) (Fin I.n) ℤ} {M : Fin d → ℕ} {u v : Pt d}
  {p q : Pt (d+I.n)} {x y c : Pt I.n} {Y : Table (d+I.n)} {ω : Vec (d+I.n)}

attribute [local irreducible] npowRec

lemma mixed_cost (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^125) :
    ((3:ℝ)^d)^3*exp (-(b^170)) ≤ exp (-(b^44))^3*exp (-(b^168)) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have ht : (3:ℝ)^d ≤ exp ((d:ℝ)*3) := by
    rw [exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [add_one_le_exp 3]) _
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht 3)
    (exp_pos _).le).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,exp_le_exp]
  norm_num
  linarith only [hd,step hb (by decide : 168 < 170),
    pow_le_pow_right₀ hp (by decide : 125 ≤ 168),
    pow_le_pow_right₀ hp (by decide : 44 ≤ 168),one_le_pow₀ hp (n:=168)]

lemma mixed_out {a u v : ℝ} (hb : 100 ≤ b) (hd : (d:ℝ) ≤ b^125)
    (ha : 0 ≤ a) (hu : exp (-(b^168))*a ≤ u)
    (hv : exp (-(b^44))^3*u ≤ ((3:ℝ)^d)^3*v) :
    exp (-(b^170))*a ≤ v := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((3:ℝ)^d)^3)
  rw [← mul_assoc]
  apply (mul_le_mul_of_nonneg_right (mixed_cost hb hd) ha).trans
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hu (by positivity)).trans hv

end DG.Progression
end FourTerm
