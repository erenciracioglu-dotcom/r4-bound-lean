module

public import FourTermBound.DVFinite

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

/-- Masses need not sum to one. In a moment calculation each independent
variable ranges over the disjoint union of the individual alphabets. -/
structure Measure (α : Type) where
  atoms : Finset α
  mass : α → ℝ
  pos : ∀ a ∈ atoms, 0 ≤ mass a

variable [DecidableEq β] {μ : β → Measure α}

def one (μ : β → Measure α) (x : β) (f : (β → α) → ℝ) (z : β → α) :=
  ∑ a ∈ (μ x).atoms, (μ x).mass a * f (Function.update z x a)

lemma interchange (μ : β → Measure α) (x y : β) (f : (β → α) → ℝ) :
    one μ x (one μ y f) = one μ y (one μ x f) := by
  by_cases he : x = y
  · rw [he]
  ext z
  simp only [one,mul_sum,Function.update_comm he]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => mul_left_comm _ _ _

def total (μ : β → Measure α) (s : Finset β) (f : (β → α) → ℝ) :=
  s.toList.foldr (one μ) f

lemma empty (μ : β → Measure α) (f : (β → α) → ℝ) : total μ ∅ f = f := by
  simp [total]

lemma outer (μ : β → Measure α) (hx : x ∉ s) (f : (β → α) → ℝ) :
    total μ (insert x s) f = one μ x (total μ s f) :=
  (toList_insert hx).foldr_eq' (f:=one μ) (fun a _ b _ h => interchange μ b a h) f

lemma carry (μ : β → Measure α) (x : β) (s : Finset β) (f : (β → α) → ℝ) :
    one μ x (total μ s f) = total μ s (one μ x f) := by
  induction s using Finset.induction_on with
  | empty => rw [empty,empty]
  | @insert y s hy ih =>
    rw [outer μ hy,outer μ hy,interchange,ih]

lemma inner (μ : β → Measure α) (hx : x ∉ s) (f : (β → α) → ℝ) :
    total μ (insert x s) f = total μ s (one μ x f) := by
  rw [outer μ hx,carry]

lemma mono (μ : β → Measure α) (s : Finset β) (h : ∀ z, f z ≤ g z) (z : β → α) :
    total μ s f z ≤ total μ s g z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simpa only [empty] using h z
  | @insert x s hx ih =>
    rw [outer μ hx,outer μ hx]
    exact sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (ih _) ((μ x).pos a ha)

lemma scale (μ : β → Measure α) (s : Finset β) (M : ℝ) (f : (β → α) → ℝ) (z : β → α) :
    total μ s (fun w => M*f w) z = M*total μ s f z := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty,empty]
  | @insert x s hx ih =>
    rw [outer μ hx,outer μ hx]
    simp only [one,ih,mul_sum,mul_left_comm M]

end DF.Tensor
end FourTerm
