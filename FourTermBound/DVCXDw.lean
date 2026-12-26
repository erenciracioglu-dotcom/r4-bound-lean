module

public import FourTermBound.DVCXOthers
public import FourTermBound.DVCXLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter
namespace CX
variable {a b m : ℕ} {L C : ℝ}

variable {P : Fin a → Form m} {Q : Fin b → Form m} {s ε X : ℝ}

variable {i : Fin a} {z u : ℝ}

namespace Residual
variable (S : Residual P Q i z)

def coefficients (x : Vec m) : Coefs a b :=
  (basis i,0) - ∑ j, S.c j x • key i j

lemma coeff_one (x : Vec m) : (S.coefficients x).1 i = 1 := by
  simp [coefficients,Prod.fst_sum,Vec,Finset.sum_apply,key_self,basis]

lemma hess_comb (x : Vec m) (k l : Fin m) :
    pencil P Q (S.coefficients x) k l =
      (P i).H k l - ∑ j, S.c j x * (other P Q i j).H k l := by
  simp only [coefficients,map_sub,key_base,map_sum,map_smul,key_form,Pi.sub_apply,
    Hess,Vec,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]

lemma dw (x : Vec m) (k l : Fin m) :
    partD l (S.w k) x = pencil P Q (S.coefficients x) k l -
      ∑ j, column (other P Q i j) k x * partD l (S.c j) x := by
  let T (j : Others i b) (y : Vec m) := column (other P Q i j) k y * S.c j y
  have ht (j : Others i b) : ContDiff ℝ 1 (T j) :=
    ((other P Q i j).grad_poly k).1.mul (S.c_smooth j)
  have he (j : Others i b) : partD l (T j) x =
      S.c j x * (other P Q i j).H k l + column (other P Q i j) k x * partD l (S.c j) x := by
    change partD l (fun y => (other P Q i j).grad y k * S.c j y) x = _
    rw [part_mul ((other P Q i j).grad_poly k).1 (S.c_smooth j),Form.hessian,mul_comm]
    rfl
  change partD l (fun y => (P i).grad y k - ∑ j, T j y) x = _
  rw [part_sub ((P i).grad_poly k).1 (ContDiff.sum fun j _ => ht j),Form.hessian,
    part_sum ht,S.hess_comb]
  simp_rw [he]
  rw [sum_add_distrib,sub_add_eq_sub_sub]

lemma lower (hg : Strong P Q C) (x : Vec m) :
    1 ≤ C * ∑ k, ∑ l, |partD l (S.w k) x| := by
  let r := ∑ k, ∑ l, |partD l (S.w k) x|
  have hl : Low (pencil P Q (S.coefficients x)) (a+b-1) r := by
    refine ⟨Others i b,inferInstance,(fun j k => column (other P Q i j) k x),
      (fun j l => partD l (S.c j) x),(card_others i b).le,fun k l => ?_⟩
    rw [← S.dw]
    exact (single_le_sum (f:=fun t => |partD t (S.w k) x|)
      (fun _ _ => abs_nonneg _) (mem_univ l)).trans
      (single_le_sum (f:=fun s => ∑ t, |partD t (S.w s) x|) (fun _ _ => by positivity) (mem_univ k))
  have h := hg (S.coefficients x).1 (S.coefficients x).2 r (by unfold r; positivity) hl i
  rwa [S.coeff_one,abs_one] at h

end Residual
end CX
end FourTerm
