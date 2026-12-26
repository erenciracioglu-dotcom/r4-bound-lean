module

public import FourTermBound.DVActualCost
public import FourTermBound.DVLargeCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}



open CoeffRow

open DM
attribute [local irreducible] thresholdLarge wideCase

open FiberSum.Cover

lemma cost_nn (p : ℕ) : 0 ≤ axisCost p := by unfold axisCost; positivity

lemma cost_small (hb : 100 ≤ B p) (hd : (d:ℝ) ≤ B p) :
    (d:ℝ)*axisCost p * 2 ≤ 1/10 := by
  have he : 160 * B p^3 ≤ exp (B p) := by
    have ht : (100:ℝ)^5 ≤ B p^5 := pow_le_pow_left₀ (by norm_num) hb _
    calc
      _ ≤ (B p / 8)^8 := by
        have h := mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ B p^3)
        linarith only [h,show 0 ≤ B p^3 by positivity]
      _ ≤ exp (B p / 8)^8 := pow_le_pow_left₀ (by positivity)
        (by linarith only [add_one_le_exp (B p/8)]) _
      _ = _ := by rw [← exp_nat_mul]; norm_num; ring
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hd (cost_nn p)) (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [axisCost,exp_neg]
  field_simp
  linarith only [he]

def basisVector {ι : Type} (i j : ι) : ℝ := if j = i then 1 else 0

lemma columns_bound {ι : Type} [Fintype ι] (S : (ι → ℝ) →ₗ[ℝ] Vec d)
    (a : ι → ℝ) (x : ι → ℝ) {v : ℝ} (hp : 0 ≤ v)
    (ha : ∀ i, |x i| ≤ a i * v) (hs : ∀ i k, a i * |S (basisVector i) k| ≤ 2*w)
    (k) :
    |S x k| ≤ Fintype.card ι * v * (2*w) := by
  have hx : x = ∑ i, x i • basisVector i := by
    funext i
    simp [Finset.sum_apply,Pi.smul_apply,basisVector]
  rw [hx,map_sum,Finset.sum_apply]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _i : ι, v * (2*w))
  · refine sum_le_sum fun i _ => ?_
    rw [map_smul,Pi.smul_apply,smul_eq_mul,abs_mul]
    apply (mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)).trans
    rw [mul_comm (a i),mul_assoc]
    exact mul_le_mul_of_nonneg_left (hs i k) hp
  rw [sum_const,card_univ,nsmul_eq_mul,mul_assoc]

end LiftLaw
end DN
end FourTerm
