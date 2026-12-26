module

public import FourTermBound.DVCXProjection

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace CX
variable {m n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {G : ι → Fin m → Vec m → ℝ} {p : Fin m → Vec m → ℝ} {z u : ℝ}

namespace Projection
variable (S : Projection G p z)

def c (j : ι) (x : Vec m) := S.b j x / S.d x

def w (k : Fin m) (x : Vec m) := p k x - ∑ j, G j k x * S.c j x

def q (x : Vec m) := ∑ k, p k x * S.w k x

def v (u : ℝ) (k : Fin m) (x : Vec m) := S.w k x / (u^2 + S.q x)

lemma normal (i : ι) (x : Vec m) :
    ∑ k, G i k x * S.w k x = z^2 * S.c i x := by
  simp only [w,mul_sub,sum_sub_distrib,mul_sum,← mul_assoc]
  rw [sum_comm (s:=univ (α:=Fin m)) (t:=univ (α:=ι)),← S.system i x]
  simp only [gram,Matrix.of_apply,add_mul,sum_add_distrib,sum_mul,ite_mul,zero_mul,
    sum_ite_eq,mem_univ,ite_true,c,add_sub_cancel_right]

lemma energy (x : Vec m) :
    S.q x = (∑ k, S.w k x ^ 2) + ∑ j, (z * S.c j x)^2 := by
  have he (k : Fin m) : p k x * S.w k x =
      S.w k x^2 + ∑ j, S.c j x * (G j k x * S.w k x) := by
    have hs : p k x = S.w k x + ∑ j, G j k x * S.c j x := by
      rw [w,sub_add_cancel]
    conv_lhs => rw [hs]
    rw [add_mul,sum_mul,sq]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  unfold q
  simp_rw [he]
  rw [sum_add_distrib,sum_comm]
  simp_rw [← mul_sum,S.normal]
  exact congrArg _ (sum_congr rfl fun j _ => by ring)

lemma q_nonneg (x : Vec m) : 0 ≤ S.q x := by rw [S.energy]; positivity

lemma w_sq (k : Fin m) (x : Vec m) : S.w k x ^ 2 ≤ S.q x := by
  rw [S.energy]
  exact (single_le_sum (f:=fun j => S.w j x^2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans
    (le_add_of_nonneg_right (by positivity))

lemma c_sq (i : ι) (x : Vec m) : (z * S.c i x)^2 ≤ S.q x := by
  rw [S.energy]
  exact (single_le_sum (f:=fun j => (z*S.c j x)^2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans
    (le_add_of_nonneg_left (by positivity))

end Projection
end CX
end FourTerm
