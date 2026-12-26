module

public import FourTermBound.DVRandomTests

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DQ
namespace Random

variable {q n l a r m : ℕ}

/-- One-sided bound for the marginal with a single modulus.
Only upper bounds for events are required. -/
def Close {α β : Type} [Fintype β] [Nonempty β] (Q : Rule α) (f : α → β) (e : ℝ) :=
  ∀ R : β → Prop, Q.prob (fun i => R (f i)) ≤ (Rule.flat β).prob R + e

variable {α : Type} {Q : Rule α} {s j d k : ℕ} {D : α → System n s j a d k}

lemma either (Q : Rule α) (L R : α → Prop) {V : α → Prop} (h : ∀ x, ¬ L x → ¬ R x → ¬ V x) :
    Q.prob V ≤ Q.prob L + Q.prob R := by
  simp only [Rule.prob]
  rw [← Q.add]
  apply Q.mono
  intro i _
  by_cases hl : L i
  · simp [hl]
    split <;> split <;> norm_num
  by_cases hr : R i
  · simp [hl,hr]
    split <;> norm_num
  simp [hl,hr,h i hl hr]

lemma test_cost [Fact q.Prime] (row : ∀ i, Fin r → Fin (D i).m)
    (col : ∀ i, Fin l → Fin (D i).m) {e : ℝ}
    (h : Close Q (fun i => linear (D i) q (col i)) e)
    (g : Close Q (fun i => mixed (D i) q (row i) (col i)) e) :
    Q.prob (fun i => ¬ spans (D i) q r) ≤
      ((q:ℝ)^n/(q:ℝ)^l+e) + ((q:ℝ)^(a+r)/(q:ℝ)^l+e) := by
  apply (either Q (fun i => deficient (linear (D i) q (col i)))
    (fun i => weak (mixed (D i) q (row i) (col i)))
    (fun i hl hr => not_not.mpr (two_tests _ _ _ hl hr))).trans
  exact add_le_add ((h deficient).trans (add_le_add linear_failure le_rfl))
    ((g weak).trans (add_le_add mixed_failure le_rfl))

end Random
end DQ
end FourTerm
