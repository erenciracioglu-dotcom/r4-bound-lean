module

public import FourTermBound.DVFiberProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

variable {E : α → ℝ} {D : β → ℝ} {Y a δ : ℝ} {w : α → ℤ}
  {f : α → ℝ → ℝ} {g : β → ℝ → ℝ}

variable {M : Matrix α α ℝ} {N N' : Matrix α β ℝ} {y y' : α → ℝ} {t t' : β → ℝ}

structure Minor (M : Matrix α α ℝ) (a : ℝ) : Prop where
  low : 1 ≤ a
  size : Fintype.card α ≤ 7
  cap : ∀ i j, |M i j| ≤ exp a
  det : exp (-a) ≤ |M.det|

lemma small_det (ha : 1 ≤ a) (hs : Fintype.card α ≤ 7)
    (hc : ∀ i j, |M i j| ≤ exp a) : |M.det| ≤ exp (56*a) := by
  have h (s : Equiv.Perm α) :
      |((s.sign:ℤ):ℝ) * ∏ i, M (s i) i| ≤ exp a^Fintype.card α := by
    have he : |((s.sign:ℤ):ℝ)| = 1 := by
      rcases Int.units_eq_one_or s.sign with hh|hh <;> rw [hh] <;> norm_num
    rw [abs_mul,he,one_mul,abs_prod]
    simpa using prod_le_prod₀ (s:=univ) (fun i _ => abs_nonneg (M (s i) i))
      (fun i _ => hc (s i) i)
  rw [Matrix.det_apply']
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (s:=univ) fun s _ => h s).trans
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_perm]
  have hn : (Fintype.card α:ℝ) ≤ 7 := by exact_mod_cast hs
  have hf : ((Fintype.card α).factorial:ℝ) ≤ exp (7*a)^Fintype.card α := by
    apply le_trans (by exact_mod_cast Nat.factorial_le_pow (Fintype.card α) :
      ((Fintype.card α).factorial:ℝ) ≤ (Fintype.card α:ℝ)^Fintype.card α)
    exact pow_le_pow_left₀ (by positivity) (by linarith only [hn,ha,add_one_le_exp (7*a)]) _
  apply (mul_le_mul_of_nonneg_right hf (by positivity : 0 ≤ exp a^Fintype.card α)).trans
  rw [← exp_nat_mul,← exp_nat_mul,← exp_add,exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_right hn (by linarith only [ha] : 0 ≤ a)]

lemma Minor.jac (h : Minor M a) : |M.det|⁻¹ ≤ exp a := by
  simpa [exp_neg] using inv_anti₀ (exp_pos _) (show exp (-a) ≤ |M.det| from h.det)

lemma Minor.inverse (h : Minor M a) (i j) : |M⁻¹ i j| ≤ exp (57*a) := by
  rw [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,abs_mul,
    abs_inv,adjugate_apply]
  have hu (r s) : |M.updateRow j (Pi.single i 1) r s| ≤ exp a := by
    by_cases hr : r=j
    · subst r
      rw [updateRow_self,Pi.single_apply]
      split_ifs <;> simp <;> linarith only [h.low,add_one_le_exp a]
    rw [updateRow_ne hr]
    exact h.cap r s
  apply (mul_le_mul h.jac (small_det h.low h.size hu) (abs_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,show a+56*a=57*a by ring]

end FiberSum
end FourTerm
