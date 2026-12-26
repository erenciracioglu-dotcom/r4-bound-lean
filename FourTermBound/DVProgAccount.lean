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

lemma margin (hb : 100 ≤ b) :
    2*exp (-(b^172)) + 2*exp (-(b^175)) ≤ exp (-(b^170)) := by
  have hp : 1 ≤ b := by linarith only [hb]
  have ha := exp_monotone (neg_le_neg (pow_le_pow_right₀ hp (by decide : 172 ≤ 175)))
  have ht : 4 ≤ exp (b^172-b^170) := by
    linarith only [add_one_le_exp (b^172-b^170),step hb (by decide : 170 < 172),
      one_le_pow₀ hp (n:=170)]
  have hu := mul_le_mul_of_nonneg_right ht (exp_pos (-(b^172))).le
  rw [← exp_add,show b^172-b^170 + -(b^172) = -(b^170) by ring] at hu
  linarith only [ha,hu]

lemma account {t u v x y : ℝ} (hb : 100 ≤ b) (ht : 0 < t)
    (hx : exp (-(b^170))*t ≤ x) (hu : x ≤ 2*u) (hv : u ≤ v+y)
    (hy : y ≤ exp (-(b^175))*t) :
    exp (-(b^172)) ≤ v / t := by
  rw [le_div_iff₀ ht]
  linarith only [hx,hu,hv,hy,mul_le_mul_of_nonneg_right (margin hb) ht.le]

lemma fits (hb : 100 ≤ b) : 4*b^185 ≤ b^280 := by
  have hp : 1 ≤ b := by linarith only [hb]
  linarith only [step hb (by decide : 185 < 280),one_le_pow₀ hp (n:=185)]

end DG.Progression
end FourTerm
