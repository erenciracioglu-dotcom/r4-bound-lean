module

public import FourTermBound.DVDIMesh

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid
namespace DI

variable {I : Box} {b t δ : ℝ} {C : ℕ}

variable {V : Progressions I.n}

/-- Bounds on an actual product of progressions at log scale b. -/
structure Slice (b : ℝ) (I : Box) (V : Progressions I.n) : Prop where
  subset : V.support ⊆ I.sites
  step : (V.step:ℝ) ≤ exp b
  length : ∀ i, (I.H i:ℝ)*exp (-b) ≤ V.len i

lemma Slice.at_axis (h : Slice b I V) (i : Fin I.n) :
    V.axis i ⊆ Ico (0:ℤ) (I.H i:ℤ) := by
  intro x hx
  obtain ⟨y,hy⟩ := V.present
  have he : Function.update y i x ∈ V.support := by
    rw [V.mem_support]
    intro j
    by_cases hh : j = i
    · subst j
      simpa using hx
    · rw [Function.update_of_ne hh]
      exact (V.mem_support y).mp hy j
  have ht := (I.mem _).mp (h.subset he) i
  simpa only [Function.update_self,mem_Ico] using ht

lemma Slice.base (h : Slice b I V) (i : Fin I.n) :
    0 ≤ V.base i ∧ V.base i < I.H i := by
  apply mem_Ico.mp
  exact h.at_axis i (mem_image.mpr
    ⟨0,mem_Ico.mpr ⟨le_rfl,by exact_mod_cast V.nonempty i⟩,by simp⟩)

lemma Slice.len (h : Slice b I V) (i : Fin I.n) : V.len i ≤ I.H i := by
  have hh := card_le_card (h.at_axis i)
  simpa [V.axis_count] using hh

lemma Slice.last (h : Slice b I V) (i : Fin I.n) :
    V.base i + (V.step:ℤ)*(V.len i-1:ℤ) < I.H i := by
  have hi := V.nonempty i
  exact (mem_Ico.mp (h.at_axis i (mem_image.mpr
    ⟨(V.len i-1:ℤ),mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩))).2

lemma support_card {n : ℕ} (V : Progressions n) :
    (V.support.card:ℝ) = ∏ i, (V.len i:ℝ) := by
  rw [← V.image_point,card_image_of_injective _ V.inj_point,Box.card,Nat.cast_prod]

end DI
end FourTerm
