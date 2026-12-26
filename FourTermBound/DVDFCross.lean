module

public import FourTermBound.DVDFLowLevels

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β κ Ω : Type} [DecidableEq α] [DecidableEq β]
  {μ : β → Measure α} {ν : Measure Ω} {a : Ω → ℝ} {X : Ω → β → α}
  {s t : Finset β} {i : β} {k q : ℕ} {C L R ε : ℝ}

variable [Fintype κ] [DecidableEq κ] {H : (κ → β) → Prop}

variable [Fintype β] {S : Finset κ} {j : κ}

variable {F : (κ → β × α) → ℝ} {v u : κ → β}

omit [DecidableEq α] [DecidableEq κ] in
lemma vanishing (μ : β → Measure α) {f g : (β → α) → ℝ} (i : β)
    (hf : ∀ w, one μ i f w = 0) (hg : ∀ w b, g (update w i b) = g w)
    (z : β → α) : total μ univ (fun w => f w*g w) z = 0 := by
  have hh : one μ i (fun w => f w*g w) = fun _ => 0 := by
    ext w
    simp only [one,hg,← mul_assoc,← sum_mul]
    exact mul_eq_zero_of_left (hf w) _
  have ht := inner μ (notMem_erase i univ) (fun w => f w*g w)
  rw [insert_erase (mem_univ i),hh] at ht
  rw [ht,zero_total]

omit [DecidableEq α] [DecidableEq κ] in
lemma Centered.cross (h : Centered μ F)
    (he : univ.image v ≠ univ.image u) (z : β → α) :
    total μ univ (fun w => entry F v w*entry F u w) z = 0 := by
  have aux (v u : κ → β) (ht : ¬ univ.image v ⊆ univ.image u) :
      total μ univ (fun w => entry F v w*entry F u w) z = 0 := by
    obtain ⟨i,hi,hu⟩ := not_subset.mp ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact vanishing μ _ (h.zero v j) (skip_entry F u _ hu) z
  by_cases ht : univ.image v ⊆ univ.image u
  · simp_rw [mul_comm (entry F v _)]
    exact aux u v (fun hh => he (Subset.antisymm ht hh))
  exact aux v u ht

omit [DecidableEq α] in
lemma Centered.square_sum (h : Centered μ F)
    (hu : ∀ v u, univ.image v = univ.image u → v ≠ u →
      ∀ w, entry F v w*entry F u w = 0) (z : β → α) :
    total μ univ (fun w => polynomial F w^2) z =
      ∑ v, total μ univ (fun w => (entry F v w)^2) z := by
  simp only [polynomial,sq,sum_mul,mul_sum,linear]
  apply sum_congr rfl
  intro v _
  apply sum_eq_single_of_mem v (mem_univ _)
  intro u _ he
  by_cases ht : univ.image v = univ.image u
  · simp only [hu u v ht.symm he,zero_total]
  exact h.cross (Ne.symm ht) z

end DF.Tensor
end FourTerm
