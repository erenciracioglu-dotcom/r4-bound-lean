module

public import FourTermBound.DVDFIntegrate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {β Ω : Type} [DecidableEq β] {μ : β → Measure Ω} {ν : Measure Ω}
  {s : Finset β} {f : (β → Ω) → ℝ} {v w : β → Ω} {k : ℕ} {ε L : ℝ}

def applyEach (g : β → Ω → Ω) (w : β → Ω) := fun i => g i (w i)

lemma apply_update (g : β → Ω → Ω) (w : β → Ω) (i : β) (a : Ω) :
    applyEach g (update w i a) = update (applyEach g w) i (g i a) := by
  ext j
  by_cases he : j = i
  · subst j; simp [applyEach]
  simp only [applyEach,update_of_ne he]

lemma transport_total (g : β → Ω → Ω) (h : ∀ i, ∀ F : Ω → ℝ,
    mass (μ i) (fun a => F (g i a)) = mass (μ i) F) (s : Finset β)
    (f : (β → Ω) → ℝ) (z : β → Ω) :
    total μ s (fun w => f (applyEach g w)) z = total μ s f (applyEach g z) := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty,empty]
  | @insert i s hi ih =>
    simp only [outer μ hi,one,ih,apply_update]
    exact h i (fun a => total μ s f (update (applyEach g z) i a))

lemma forget (μ : β → Measure Ω) (s : Finset β) (f : (β → Ω) → ℝ)
    (he : ∀ i ∉ s, v i = w i) : total μ s f v = total μ s f w := by
  induction s using Finset.induction_on generalizing v w with
  | empty => rw [show v = w from funext fun i => he _ (notMem_empty _)]
  | @insert i s hi ih =>
    rw [outer μ hi]
    apply sum_congr rfl
    intro a _
    congr 1
    apply ih
    intro j hj
    by_cases h : j = i
    · subst j; simp
    simp only [update_of_ne h,he j (by simp [h,hj])]

variable [Fintype β]

lemma total_local (hn : Normal μ) (hs : LocalTo s f) :
    total μ univ f = total μ s f :=
  marginal hn (subset_univ _) (fun i hi _ _ => hs _ _ fun j hj =>
    update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _)

lemma shifted_local (hn : Normal μ) (hs : LocalTo s f) (g : β → Ω → Ω)
    (h : ∀ i, ∀ F : Ω → ℝ, mass (μ i) (fun a => F (g i a)) = mass (μ i) F)
    (z : β → Ω) :
    total μ s (fun w => f (applyEach g w)) z = total μ univ f z := by
  rw [transport_total g h,← total_local hn hs]
  exact forget _ _ _ (by simp)


end DF.Tensor
end FourTerm
