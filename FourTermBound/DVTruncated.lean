module

public import FourTermBound.DVModSystem
public import FourTermBound.DVRestrictRule

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {j s n a d k : ℕ} {D : System j s n a d k} {x : ℝ}

lemma Branch.mass_pos (R : Branch D) : 0 < R.mass := by
  have hp := R.pos
  have hh := D.step
  unfold mass
  positivity

lemma Branch.reweight_cap (R : Branch D) (i b u v) {F : Pt d → Pt k → ℝ}
    (h : TestMod D.M F) : |R.reweight i b u v F| ≤ R.mass := by
  rw [reweight]
  split
  · rw [abs_mul,abs_of_pos R.mass_pos]
    exact mul_le_of_le_one_right R.mass_pos.le (h.1 _ _)
  · rw [abs_zero]
    exact R.mass_pos.le

def tail (x : ℝ) := exp (-(x^200)/2)

def Truncated (D : System j s n a d k) (x : ℝ) : Prop :=
  ∃ (α : Type) (Q : Rule α) (R : α → Branch D), (∀ z, ((R z).g:ℝ) ≤ exp (x^200)) ∧
    ∀ i b u v F, TestMod D.M F →
      |D.conditional i b u v F - Q.apply (fun z => (R z).reweight i b u v F)| ≤ tail x

theorem Expansion.truncate (h : Expansion D x) (hx : 100 ≤ x) : Truncated D x := by
  obtain ⟨α,Q,R,hq,hr⟩ := h
  let P (z : α) := ((R z).g:ℝ) ≤ exp (x^200)
  let f (z : α) := (R z).mass * ((R z).g:ℝ)
  have ht : Q.apply (fun z => exp (-(x^200))*f z) ≤ tail x := by
    rw [Rule.mul]
    apply (mul_le_mul_of_nonneg_left hq (exp_pos _).le).trans
    rw [← exp_add,tail,exp_le_exp]
    linarith only [power_step hx (by decide : 150 < 200),pow_nonneg
      (by linarith only [hx] : 0 ≤ x) 150]
  refine ⟨{z // P z},Q.restrict P,fun z => R z.val,fun z => z.property,?_⟩
  intro i b u v F hF
  rw [hr i b u v F hF]
  apply le_trans _ ht
  apply Q.restriction_error P (fun z => (R z).reweight i b u v F)
  · exact fun z _ => mul_nonneg (exp_pos _).le
      (mul_nonneg (R z).mass_pos.le (Nat.cast_nonneg _))
  intro z _ hz
  have he := le_of_not_ge (show ¬ ((R z).g:ℝ) ≤ exp (x^200) from hz)
  apply ((R z).reweight_cap i b u v hF).trans
  unfold f
  rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _)]
  exact mul_le_mul_of_nonneg_left he (R z).mass_pos.le

/-- The dimension and size hypotheses in DQ §3 specialized to B₀ = x³. -/
structure Suitable (D : System j s n a d k) (x : ℝ) (r : ℕ) : Prop where
  count : (D.m:ℝ)+j+a+d+k+(n+s:ℕ)+log D.h ≤ x^3
  rank : Nstar a (a+(d+k)) + 2*j + 2*(a+(d+k))*(j+(n+s)) + 2 ≤ r
  good : D.Good r

def Representation (C : ℕ) : Prop :=
  ∀ (j s n a d k r : ℕ) (D : System j s n a d k) (x : ℝ),
    100 ≤ x → (C:ℝ) ≤ x → Suitable D x r → Expansion D x

end DQ
end FourTerm
