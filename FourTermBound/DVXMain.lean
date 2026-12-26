module

public import FourTermBound.DVXBudgetB
public import FourTermBound.DVXSingleInputs

@[expose] public section

noncomputable section
namespace FourTerm
namespace DX

variable {D : ℕ} {A H ε : ℝ}

/-- DV with the single-frequency input proved. Of the two estimates that
`single_conditional` assumes, only the return contacts remain; `CZ.Financed`
and the lower bound on `D` are conditions on the sizes of the parameters. -/
theorem contacts_only (h : CZ.Financed D A H ε) (hD : bigD A H ε ≤ (D:ℝ))
    (ds : SampleContacts (DI.Sample.constant D ^ 8) (ε/32)) : Claim :=
  single_conditional h
    (single_input (by linarith only [h.paid.scale]) h.paid.cost h.paid.pos h.paid.small hD) ds

/-- The conditions on the sizes of the parameters can be met together: for every
large `H`, every small `ε`, every large `A` and every large `D`, the return
contacts at these parameters give DV. -/
theorem contacts_suffice (hh : 10^150 ≤ H) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ D₀ : ℕ, ∀ D ≥ D₀,
        SampleContacts (DI.Sample.constant D ^ 8) (ε/32) → Claim := by
  obtain ⟨ε₀,hε₀,hav⟩ := CZ.available hh
  refine ⟨ε₀,hε₀,fun ε hε hεε => ?_⟩
  obtain ⟨A₀,hA⟩ := hav ε hε hεε
  refine ⟨A₀,fun A hAA => ?_⟩
  obtain ⟨D₀,hD⟩ := hA A hAA
  refine ⟨max D₀ ⌈bigD A H ε⌉₊,fun D hDD ds => ?_⟩
  have h1 : D₀ ≤ D := le_trans (le_max_left _ _) hDD
  have h2 : bigD A H ε ≤ (D:ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr (le_trans (le_max_right _ _) hDD))
  exact contacts_only (hD D h1) h2 ds

end DX
end FourTerm
