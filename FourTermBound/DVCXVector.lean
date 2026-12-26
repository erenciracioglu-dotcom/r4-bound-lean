module

public import FourTermBound.DVCXJac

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

def weight (u : ℝ) (x : Vec m) := S.q x / (u^2 + S.q x)

lemma weight_cont (hu : 0 < u) : Continuous (S.weight u) :=
  S.q_cont.div (continuous_const.add S.q_cont)
    fun x => (show 0 < u^2 + S.q x by have := S.q_nonneg x; positivity).ne'

lemma weight_le (hu : 0 < u) (x : Vec m) : S.weight u x ≤ 1 := by
  have := S.q_nonneg x
  exact (div_le_one (by positivity : 0 < u^2+S.q x)).mpr (le_add_of_nonneg_left (sq_nonneg _))

def err (u : ℝ) (x : Vec m) : Coefs a b :=
  (∑ k, S.v u k x • jac P Q k x) - S.weight u x • (basis i,0)

theorem err_bound (hu : 0 < u) (x : Vec m) : ‖S.err u x‖ ≤ z/u := by
  have hn := (div_pos S.reg hu).le
  rw [Prod.norm_def,max_le_iff,pi_norm_le_iff_of_nonneg hn,pi_norm_le_iff_of_nonneg hn]
  constructor
  · intro j
    simp only [err,Prod.fst_sub,Prod.fst_sum,Prod.smul_fst,Pi.sub_apply,Vec,
      Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jac,Real.norm_eq_abs]
    by_cases hj : j = i
    · subst j
      simp only [basis,ite_true,mul_one]
      have he := S.v_target u x
      rw [show ∑ k, S.v u k x * (P i).grad x k = S.weight u x from he,sub_self,abs_zero]
      exact hn
    simp only [basis,ite_eq_right (Ne.symm hj),mul_zero,sub_zero]
    exact S.v_rest hu ⟨Sum.inl j,fun h => hj (Sum.inl.inj h)⟩ x
  intro j
  simp only [err,Prod.snd_sub,Prod.snd_sum,Prod.smul_snd,smul_zero,sub_zero,Vec,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,jac,Real.norm_eq_abs]
  exact S.v_rest hu ⟨Sum.inr j,by simp⟩ x

end Residual
end CX
end FourTerm
