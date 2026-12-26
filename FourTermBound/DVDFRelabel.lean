module

public import FourTermBound.DVDFSection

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

variable [DecidableEq γ] {v : γ → β}
open Function

lemma rename_update (hv : Injective v) (z : β → α) (i : γ) (a : α) :
    update z (v i) a ∘ v = update (z ∘ v) i a := by
  ext j
  by_cases he : j = i
  · subst j
    simp
  simp [he,update_of_ne (hv.ne he)]

lemma relabel (μ : β → Measure α) (hv : Injective v) (J : Finset γ)
    (F : (γ → α) → ℝ) (z : β → α) :
    total μ (J.image v) (fun w => F (w ∘ v)) z = total (μ ∘ v) J F (z ∘ v) := by
  induction J using Finset.induction_on generalizing z with
  | empty => simp only [image_empty,empty]
  | @insert i J hi ih =>
    have hn : v i ∉ J.image v := fun h => hi (by obtain ⟨j,hj,he⟩ := mem_image.mp h; exact hv he ▸ hj)
    rw [image_insert,outer μ hn,outer _ hi]
    simp only [one,ih,rename_update hv,comp_apply]

lemma Sections.relabel [Fintype γ] {F : (γ → α) → ℝ}
    (hv : Injective v) (h : Sections (μ ∘ v) univ F M) :
    Sections μ (univ.image v) (fun w => F (w ∘ v)) M := by
  refine ⟨fun z => h.pos _,?_,?_⟩
  · intro x hx z a
    apply congrArg F
    ext i
    exact update_of_ne (show v i ≠ x from fun he => hx (mem_image.mpr ⟨i,mem_univ _,he⟩)) _ _
  intro t ht z
  let J := univ.filter (fun i => v i ∈ t)
  have hh : J.image v = t := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp hi).2
    intro hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp (ht hx)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hx⟩,rfl⟩
  rw [← hh,Tensor.relabel μ hv J (fun w => F w^2)]
  exact h.sq J (subset_univ _) _

end DF.Tensor
end FourTerm
