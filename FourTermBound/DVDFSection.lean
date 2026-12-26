module

public import FourTermBound.DVDFExpectation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
variable {α β γ : Type} {s t u : Finset β} {x y : β} {z : β → α}
  {f g : (β → α) → ℝ} {M : ℝ} {i j : γ} {J : Finset γ}

variable [DecidableEq β] {μ : β → Measure α}

/-- A nonnegative tensor with bounded square sum on every section,
including the empty and the full sets of free slots. -/
structure Sections (μ : β → Measure α) (s : Finset β) (f : (β → α) → ℝ) (M : ℝ) : Prop where
  pos : ∀ z, 0 ≤ f z
  skip : ∀ x, x ∉ s → ∀ z a, f (Function.update z x a) = f z
  sq : ∀ t ⊆ s, ∀ z, total μ t (fun w => f w^2) z ≤ M^2

lemma Sections.cap (h : Sections μ s f M) (hM : 0 ≤ M) (z : β → α) : f z ≤ M := by
  have he := h.sq ∅ (empty_subset _) z
  rw [empty] at he
  exact le_of_sq_le_sq he hM

def collapse (μ : β → Measure α) (x : β) (f : (β → α) → ℝ) (z : β → α) :=
  √(one μ x (fun w => f w^2) z)

lemma collapse_sq (μ : β → Measure α) (x : β) (f : (β → α) → ℝ) (z : β → α) :
    collapse μ x f z ^ 2 = one μ x (fun w => f w^2) z :=
  sq_sqrt (sum_nonneg fun a ha => mul_nonneg ((μ x).pos a ha) (sq_nonneg _))

lemma Sections.reduce (h : Sections μ s f M) (hx : x ∈ s) :
    Sections μ (s.erase x) (collapse μ x f) M := by
  refine ⟨fun _ => sqrt_nonneg _,?_,?_⟩
  · intro y hy z a
    by_cases he : y = x
    · subst y
      simp [collapse,one]
    have ht : y ∉ s := fun h' => hy (mem_erase.mpr ⟨he,h'⟩)
    simp only [collapse,one,Function.update_comm he,h.skip y ht]
  intro t ht z
  have he : x ∉ t := fun h' => notMem_erase x s (ht h')
  have hs : insert x t ⊆ s := insert_subset hx (ht.trans (erase_subset _ _))
  simp only [collapse_sq,← inner μ he]
  exact h.sq _ hs z

lemma pair (μ : β → Measure α) (x : β) (f g : (β → α) → ℝ) (z : β → α) :
    one μ x (fun w => f w*g w) z ≤ collapse μ x f z * collapse μ x g z := by
  let v (f : (β → α) → ℝ) (a : α) := √((μ x).mass a)*f (Function.update z x a)
  have he (f : (β → α) → ℝ) :
      (∑ a ∈ (μ x).atoms, v f a ^ 2) = one μ x (fun w => f w^2) z :=
    sum_congr rfl fun a ha => by unfold v; rw [mul_pow,sq_sqrt ((μ x).pos a ha)]
  have ht := Real.sum_mul_le_sqrt_mul_sqrt (μ x).atoms (v f) (v g)
  rw [he,he] at ht
  refine le_trans (le_of_eq ?_) ht
  apply sum_congr rfl
  intro a ha
  unfold v
  rw [mul_mul_mul_comm,← sq,sq_sqrt ((μ x).pos a ha)]

end DF.Tensor
end FourTerm
