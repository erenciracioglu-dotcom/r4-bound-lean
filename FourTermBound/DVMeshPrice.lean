module

public import FourTermBound.DVMeshBudget
public import FourTermBound.DVMeshBuild

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Matrix
namespace DG.Mesh

variable {n k l : ℕ} {Y A Z : Table n} {L ω x y z : Vec n}
  {i j : Fin n} {s t r b : ℝ} {p q : Pt n}

attribute [local irreducible] npowRec

lemma fee (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) :
    price n (depth b) ≤ exp (b^136) := by
  have h : 1 ≤ b := by linarith only [hb]
  have ht : initial n ≤ exp (b^130) := by
    apply (mul_le_mul (factorial_price hb hn) (four_price hb hn) (by positivity)
      (by positivity)).trans
    rw [← exp_add,exp_le_exp]
    linarith only [step hb (by decide : 129 < 130),one_le_pow₀ h (n:=129)]
  apply (mul_le_mul (pow_le_pow_left₀ (by unfold initial; positivity) ht (depth b))
    (four_price hb hn) (by positivity) (by positivity)).trans
  rw [← exp_nat_mul,← exp_add,exp_le_exp]
  have hd := mul_le_mul_of_nonneg_right (depth_bound hb) (show 0 ≤ b^130 by positivity)
  rw [← pow_add,show 3+130 = (133:ℕ) from rfl] at hd
  linarith only [hd,step hb (by decide : 133 < 136),
    pow_le_pow_right₀ h (by decide : 129 ≤ 133),one_le_pow₀ h (n:=133)]

lemma Full.in_bound (h : Full A L Y ω (depth b))
    (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b^126) (hx : Scale L x s) (hs : 0 ≤ s) :
    Bounded (index (Y*A) x) (exp (b^140)*s) := by
  intro i
  apply (h.backward hx hs i).trans
  apply mul_le_mul_of_nonneg_right _ hs
  apply (mul_le_mul (factorial_price hb hn) (fee hb hn)
    (by unfold price initial; positivity) (by positivity)).trans
  rw [← exp_add,exp_le_exp]
  linarith only [step hb (by decide : 129 < 140),step hb (by decide : 136 < 140),
    one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=140)]

lemma Full.out_bound (h : Full A L Y ω (depth b)) (hb : 100 ≤ b)
    (hn : (n:ℝ) ≤ b^126) (hA : |vol A| ≤ exp (b^175) * ∏ j, L j)
    (hz : Bounded z s) (hs : 0 ≤ s) :
    Scale L (place (Y*A) z) (exp (b^178)*s) := by
  apply (h.direct hA hz hs).mono h.scale
  apply mul_le_mul_of_nonneg_right _ hs
  apply (mul_le_mul (rank_price hb hn) (mul_le_mul_of_nonneg_right
    (fee hb hn) (exp_pos _).le) (by unfold price initial; positivity) (by positivity)).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [step hb (by decide : 3 < 178),step hb (by decide : 136 < 178),
    step hb (by decide : 175 < 178),one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=178)]

end DG.Mesh
end FourTerm
