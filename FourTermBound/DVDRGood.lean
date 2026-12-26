module

public import FourTermBound.DVDRTail

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

namespace Selection
variable (H : Selection V l κ)

include H in
lemma good (hk : 0 < κ) (hl : 2 ≤ l) :
    ∀ᵐ x ∂cubeLaw m, (V x).A.Good (factor V x) := by
  have hn : ∀ᵐ x ∂cubeLaw m, ¬ ∃ i, |(V x).A.second i| ≤ 0 := by
    have he := H.second_small hk (le_refl 0)
    simp only [zero_div,mul_zero,zero_pow (by omega : l-1 ≠ 0)] at he
    rw [ae_iff]
    simp only [not_not]
    exact (measureReal_eq_zero_iff).mp (le_antisymm he measureReal_nonneg)
  apply hn.mono
  intro x hx
  have h₁ (i : Fin a) : 0 < |(V x).A.second i| := lt_of_not_ge fun hi => hx ⟨i,hi⟩
  have h₂ (i : Fin a) := (h₁ i).trans_le (H.top x i)
  refine ⟨factor_one V x,fun i => abs_pos.mp (h₂ i),fun i => abs_pos.mp (h₁ i),
    ?_,factor_le V x⟩
  exact fun i => ((inv_le_inv₀ (h₂ i) (h₁ i)).mpr (H.top x i)).trans (factor_le V x i)

end Selection
end DR
end FourTerm
