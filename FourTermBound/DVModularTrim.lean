module

public import FourTermBound.DVMomentPlan

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DQ
variable {j s n a d k p e q r : ℕ} {D : System j s n a d k} {W : Inverse D} {x : ℝ}

attribute [local irreducible] B rank


variable {z : ℝ}

structure Trimmed (D : System j s n a d k) (x z : ℝ) where
  α : Type
  Q : Rule α
  branch : α → Branch D
  size : ∀ r, ((branch r).g:ℝ) ≤ exp (z^25)
  cost : Q.apply (fun r => (branch r).mass) ≤ exp (x^12)
  close : ∀ i b u v,
    |D.load i b u v - Q.apply (fun r => (branch r).mask i b u v)| ≤ exp (-(z^24))

namespace Branch
variable (R : Branch D)

lemma mask_nn (i b u v) : 0 ≤ R.mask i b u v := by
  rw [mask]
  split
  · exact R.mass_pos.le
  exact le_rfl

lemma mask_cap (i b u v) : |R.mask i b u v| ≤ R.mass := by
  rw [abs_of_nonneg (R.mask_nn i b u v),mask]
  split
  · exact le_rfl
  exact R.mass_pos.le

lemma moment_le : R.mass ≤ R.mass*(R.g:ℝ) :=
  le_mul_of_one_le_right R.mass_pos.le (by exact_mod_cast R.pos)

end Branch

def MomentPlan.trim (H : MomentPlan D x) (hx : 100 ≤ x) (hz : x ≤ z) : Trimmed D x z := by
  let S (t : H.α) := ((H.branch t).g:ℝ) ≤ exp (z^25)
  let C (t : H.α) := (H.branch t).mass * ((H.branch t).g:ℝ)
  refine ⟨{t // S t},H.Q.restrict S,fun t => H.branch t.val,fun t => t.property,?_,?_⟩
  · rw [H.Q.restrict_apply S (fun t => (H.branch t).mass)]
    apply le_trans _ H.moment
    apply Rule.mono
    intro t _
    split
    · exact (H.branch t).moment_le
    exact (H.branch t).mass_pos.le.trans (H.branch t).moment_le
  intro i b u v
  rw [H.value]
  have ht : H.Q.apply (fun t => exp (-(z^25))*C t) ≤ exp (-(z^24)) := by
    rw [Rule.mul]
    apply (mul_le_mul_of_nonneg_left H.moment (exp_pos _).le).trans
    rw [← exp_add,exp_le_exp]
    have hs := hx.trans hz
    linarith only [power_step hs (by decide : 24 < 25),
      pow_le_pow_left₀ (by linarith only [hx] : 0 ≤ x) hz 12,
      pow_le_pow_right₀ (by linarith only [hs] : 1 ≤ z) (by decide : 12 ≤ 24),
      one_le_pow₀ (by linarith only [hs] : 1 ≤ z) (n:=24)]
  apply le_trans _ ht
  apply H.Q.restriction_error S (fun t => (H.branch t).mask i b u v)
  · intro t _
    exact mul_nonneg (exp_pos _).le ((H.branch t).mass_pos.le.trans (H.branch t).moment_le)
  intro t _ h
  apply ((H.branch t).mask_cap i b u v).trans
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact mul_le_mul_of_nonneg_left (lt_of_not_ge h).le (H.branch t).mass_pos.le

end DQ
end FourTerm
