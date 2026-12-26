module

public import FourTermBound.DVWholeAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum.Split
open Matrix MeasureTheory Cover
open scoped ENNReal
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {e e' : α ↪ ι} {R : Matrix α ι ℤ}
  {g g' : (α → ℝ) → ℝ} {f : (ι → ℝ) → ℝ}

open Cover.Block
variable {β : Type} [Fintype β] {A : Matrix α α ℤ} {B : Matrix α β ℤ}
  {y : α → ℝ}

lemma realize {F : (α → ℝ) → (β → ℝ) → ℝ}
    (hA : A.det ≠ 0) (hy : value A B F y ≠ 0) :
    ∃ v t, mapOut A B v t = y ∧ F v t ≠ 0 := by
  by_contra! hh
  apply hy
  have he : plane A B F y = 0 :=
    funext fun t => hh _ t (out_solved hA B y t)
  simp [value,he]

lemma realize_picked (h : (left e R).det ≠ 0) (hy : picked e R f y ≠ 0) :
    ∃ x, (real R).mulVec x = y ∧ f x ≠ 0 := by
  obtain ⟨v,t,he,ht⟩ := realize (B:=right e R) (F:=divideAt e f) h hy
  exact ⟨unsplit e (v,t),by rw [mul_real]; exact he,ht⟩

lemma picked_nn (e : α ↪ ι) (R : Matrix α ι ℤ) (hf : ∀ v, 0 ≤ f v) (y) :
    0 ≤ picked e R f y :=
  value_nonneg _ _ (fun _ _ => hf _) _

lemma realize_rows {γ : Type} {F : γ → (ι → ℝ) → ℝ} {G : γ → (α → ℝ) → ℝ}
    (h : ∀ i, ∃ e : α ↪ ι, (left e R).det ≠ 0 ∧ picked e R (F i) = G i)
    (u : α × γ → ℝ) (hu : ∀ i, G i (take u i) ≠ 0) :
    ∃ x : ι × γ → ℝ, (∀ i, (real R).mulVec (take x i) = take u i) ∧
      ∀ i, F i (take x i) ≠ 0 := by
  have hw (i) : ∃ v, (real R).mulVec v = take u i ∧ F i v ≠ 0 := by
    obtain ⟨e,he,hi⟩ := h i
    apply realize_picked he
    rw [hi]
    exact hu i
  choose v hv hu using hw
  exact ⟨fun p => v p.2 p.1,hv,hu⟩

end FiberSum.Split
end FourTerm
