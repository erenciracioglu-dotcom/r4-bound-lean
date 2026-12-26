module

public import FourTermBound.DVDFRelabel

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

open Function

def Normal (μ : β → Measure α) :=
  ∀ x, ∑ a ∈ (μ x).atoms, (μ x).mass a = 1

lemma linear (μ : β → Measure α) (s : Finset β) (J : Finset γ)
    (F : γ → (β → α) → ℝ) (z : β → α) :
    total μ s (fun w => ∑ j ∈ J, F j w) z = ∑ j ∈ J, total μ s (F j) z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp only [empty]
  | @insert x s hx ih =>
    simp only [outer μ hx,one,ih,mul_sum]
    rw [sum_comm]

lemma constant (hn : Normal μ) (s : Finset β) (M : ℝ) (z : β → α) :
    total μ s (fun _ => M) z = M := by
  induction s using Finset.induction_on generalizing z with
  | empty => rw [empty]
  | @insert x s hx ih =>
    simp only [outer μ hx,one,ih,← sum_mul,hn x,one_mul]

lemma abs_total (μ : β → Measure α) (s : Finset β) (f : (β → α) → ℝ) (z : β → α) :
    |total μ s f z| ≤ total μ s (fun w => |f w|) z := by
  induction s using Finset.induction_on generalizing z with
  | empty => simp only [empty,le_refl]
  | @insert x s hx ih =>
    rw [outer μ hx,outer μ hx]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro a ha
    rw [abs_mul,abs_of_nonneg ((μ x).pos _ ha)]
    exact mul_le_mul_of_nonneg_left (ih _) ((μ x).pos _ ha)

lemma marginal (hn : Normal μ) (ht : t ⊆ s)
    (hf : ∀ x, x ∉ t → ∀ z a, f (update z x a) = f z) :
    total μ s f = total μ t f := by
  have hu (u : Finset β) (hd : ∀ x ∈ u, x ∉ t) : total μ (u ∪ t) f = total μ t f := by
    induction u using Finset.induction_on with
    | empty => rw [empty_union]
    | @insert x u hx ih =>
      have hn' := hd x (mem_insert_self _ _)
      have he : one μ x f = f := by
        ext z
        simp only [one,hf x hn',← sum_mul,hn x,one_mul]
      have hm : x ∉ u ∪ t := by simp [hx,hn']
      rw [insert_union,inner μ hm,he,ih (fun a ha => hd _ (mem_insert_of_mem ha))]
  simpa only [sdiff_union_of_subset ht] using hu (s \ t) (fun x hx => (mem_sdiff.mp hx).2)

variable [DecidableEq γ] [Fintype γ] {v : γ → β}
lemma mapped (hn : Normal μ) (hv : Injective v) (ht : ∀ i, v i ∈ s)
    (F : (γ → α) → ℝ) (z : β → α) :
    total μ s (fun w => F (w ∘ v)) z = total (μ ∘ v) univ F (z ∘ v) := by
  apply Eq.trans _ (relabel μ hv univ F z)
  refine congrFun (marginal hn (image_subset_iff.mpr fun i _ => ht i) ?_) z
  intro x hx w a
  apply congrArg F
  ext i
  exact update_of_ne (show v i ≠ x from fun he => hx (mem_image.mpr ⟨i,mem_univ _,he⟩)) _ _

end DF.Tensor
end FourTerm
