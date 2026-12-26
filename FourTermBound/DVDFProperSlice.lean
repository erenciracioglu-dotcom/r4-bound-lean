module

public import FourTermBound.DVDFSliceSlot
public import FourTermBound.DVDFRange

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

lemma split_slot (hj : j ∉ S) (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α)
    (a : Ω → ℝ) (H : (κ → β) → Prop) (z : κ → β × α) :
    ∃ T : Finset (Rest j), sectionSum μ (array μ ν X a H) S z =
      3^2*sectionSum μ (array μ ν X (freeze μ X a (z j).1 (z j).2) (fixLabel H j (z j).1))
        T (cut j z) := by
  let T : Finset (Rest j) := univ.filter (fun t => t.val ∈ S)
  have ht : T.image Subtype.val = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨l,hl,rfl⟩ := mem_image.mp hi
      exact (mem_filter.mp hl).2
    intro hi
    have hn : i ≠ j := fun he => hj (he ▸ hi)
    exact mem_image.mpr ⟨⟨i,mem_erase.mpr ⟨hn,mem_univ _⟩⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
  refine ⟨T,?_⟩
  have hh := put_total (bundle μ) j (z j) (fun w => array μ ν X a H w ^ 2) (cut j z) T
  rw [ht,rebuild] at hh
  simp only [array_put,mul_pow,scale] at hh
  exact hh

lemma absent (h : legal s H) (hj : j ∉ S) (z : κ → β × α) (ht : (z j).1 ∉ s)
    (μ : β → Measure α) (ν : Measure Ω) (X : Ω → β → α) (a : Ω → ℝ) :
    sectionSum μ (array μ ν X a H) S z = 0 := by
  obtain ⟨T,he⟩ := split_slot hj μ ν X a H z
  have hh (v) : ¬fixLabel H j (z j).1 v := by
    intro hv
    have hu := (h _ hv).2 j
    rw [put_self] at hu
    exact ht hu
  rw [he,sectionSum]
  simp only [array,ite_eq_right (hh _),zero_pow (by decide : (2:ℕ) ≠ 0),zero_total,mul_zero]

lemma three_cost (hr : 3 ≤ R) (k : ℕ) :
    3^2*(R^(2*k))^2 ≤ (R^(2*(k+1)))^2 := by
  have hp : 0 ≤ R := by linarith only [hr]
  rw [mul_add,mul_one,pow_add,mul_comm (R^(2*k)),← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right (show 3 ≤ R^2 by nlinarith only [hr]) (by positivity)) _

end DF.Tensor
end FourTerm
