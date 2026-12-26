module

public import FourTermBound.DVSimpleInputs

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI.Sample
variable {I J : Box} {n m N : ℕ} {f : Pt I.n → ℝ} {a c b t : ℝ}

variable {ε : ℝ} {U : Fin I.n → ℕ} {V : Slopes I.n J.n} {P : Path I.n J.n}

variable {C D : ℕ} {z α β : ℝ} {A : Item}
open Cover



lemma scalar_event {α : Type} (Q : Rule α) (Z : α → ℝ) (hb : 0 ≤ b)
    (h : ∀ W : α → ℝ, (∀ x, 0 ≤ W x ∧ W x ≤ 1) →
      Q.apply (fun i => W i*Z i) ≤ exp (-(3*b))) :
    Q.prob (fun i => exp (-b) < Z i) ≤ exp (-b) := by
  let W : α → ℝ := fun i => if exp (-b) < Z i then 1 else 0
  have he : Q.apply (fun i => exp (-b)*W i) ≤ Q.apply (fun i => W i*Z i) := by
    apply Q.mono
    intro i _
    by_cases hi : exp (-b) < Z i
    · simpa only [W,ite_eq_left hi,mul_one,one_mul] using hi.le
    simp [W,hi]
  apply le_of_mul_le_mul_left _ (exp_pos (-b))
  rw [Rule.prob,← Q.mul]
  apply (he.trans (h W (by intro i; unfold W; split <;> norm_num))).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hb]

lemma scalar_zero {α : Type} (Q : Rule α) (Z : α → ℝ)
    (h : ∀ i ∈ Q.nodes, Z i ≤ 0) (W : α → ℝ) (hw : ∀ i, 0 ≤ W i ∧ W i ≤ 1) :
    Q.apply (fun i => W i*Z i) ≤ exp (-(3*b)) :=
  (Q.cap le_rfl fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i).1 (h i hi)).trans
    (exp_pos _).le

end DI.Sample
end FourTerm
