module

public import FourTermBound.DVPositiveInputs
public import FourTermBound.DVCZLinear

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {D : ℕ} {A H ε : ℝ}

structure CZ.Financed (D : ℕ) (A H ε : ℝ) : Prop where
  paid : DC.Paid D A H ε
  narrow : ε ≤ CZ.margin H/16
  high : CZ.priceFloor H ≤ A

theorem CZ.finance (hh : 10^150 ≤ H) (he : 0 < ε) (hs : ε ≤ CZ.margin H/16) :
    ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ D₀ : ℕ, ∀ D ≥ D₀, CZ.Financed D A H ε := by
  have h₁ : 1 ≤ H := by linarith only [hh]
  have he' : ε ≤ 1/4 := by linarith only [CZ.margin_cap h₁,hs]
  refine ⟨max 4 (CZ.priceFloor H),fun A hA => ?_⟩
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hA
  obtain ⟨D₀,h⟩ := DC.choose_ambient hh h₁ he he'
  exact ⟨D₀,fun D hd => ⟨h D hd,hs,h₂⟩⟩

theorem CZ.available (hh : 10^150 ≤ H) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ A₀ : ℝ, ∀ A ≥ A₀, ∃ D₀ : ℕ, ∀ D ≥ D₀, CZ.Financed D A H ε :=
  ⟨CZ.margin H/16,div_pos (CZ.positive_margin (by linarith only [hh])) (by norm_num),
    fun _ he hs => CZ.finance hh he hs⟩

theorem CZ.Financed.linear (h : CZ.Financed D A H ε) : DC.LinearInput D A H ε :=
  CZ.verified_linear _ (by linarith only [h.paid.scale]) h.paid.pos.le h.narrow h.high

theorem CZ.Financed.uniform (h : CZ.Financed D A H ε) (hb : DC.PairInput D A H ε) :
    DI.Uniform (DI.Sample.constant D ^ 8) (ε/8) := h.paid.uniform h.linear hb

/-- DV with the linear cut input proved. The two remaining estimates
are simultaneous comparison for shifts and the return contacts. -/
theorem after_cz_conditional (h : CZ.Financed D A H ε)
    (hb : DC.PairInput D A H ε)
    (ds : SampleContacts (DI.Sample.constant D ^ 8) (ε/32)) : Claim :=
  positive_conditional h.paid h.linear hb ds

end FourTerm
