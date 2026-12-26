module

public import FourTermBound.DVMeshRamp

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

lemma rank_base (hb : 100 ≤ b) : b ≤ b^40 :=
  le_self_pow₀ (by linarith only [hb]) (by decide)

lemma parameter_cost (hb : 100 ≤ b) :
    33000*b^40 ≤ b^44 := by
  linarith only [step hb (by decide : 40 < 41),step hb (by decide : 41 < 42),
    step hb (by decide : 42 < 44),one_le_pow₀ (by linarith only [hb] : 1 ≤ b) (n:=40)]

lemma shift_cost (hb : 100 ≤ b) :
    exp (-(b^44)) ≤ exp (-31603*b^40) := by
  apply exp_monotone
  linarith only [parameter_cost hb,one_le_pow₀ (by linarith only [hb] : 1 ≤ b) (n:=40)]

lemma lift_cost {m n k : ℕ} (hb : 100 ≤ b)
    (hn : (m:ℝ) ≤ exp (32000*b^40)*n) (hk : (n:ℝ) ≤ exp (b^166)*k) :
    exp (-(b^168))*m ≤ k := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  apply hn.trans
  apply (mul_le_mul_of_nonneg_left hk (exp_pos _).le).trans
  rw [← mul_assoc,← exp_add]
  have hp : 1 ≤ b := by linarith only [hb]
  exact mul_le_mul_of_nonneg_right (exp_monotone (by
    linarith only [parameter_cost hb,pow_le_pow_right₀ hp (by decide : 44 ≤ 166),
      one_le_pow₀ hp (n:=40),step hb (by decide : 166 < 168)])) (Nat.cast_nonneg _)

end DG.Progression
end FourTerm
