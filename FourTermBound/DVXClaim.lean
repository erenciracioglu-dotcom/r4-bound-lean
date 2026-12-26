module

public import FourTermBound.DVXMain
public import FourTermBound.DVXFinalSizes

@[expose] public section

/-!
# The statement `FourTerm.Claim` without hypotheses

Written by Claude.

`contacts_suffice` (file `DVXMain`) derives `Claim` from Astra's statement
`SampleContacts` at suitable parameters; `sample_contacts` (file
`DVXFinalSizes`) is `SampleContacts` at all parameters. Together they give
`Claim`, the statement of the file `DVStatement`:

  there are `c > 0` and `N₀` such that for every `N ≥ N₀` a subset of
  `{1, ..., N}` without four terms in arithmetic progression has at most
  `N * exp (-c * (log N)^(1/10^44))` elements.

This file only joins the two results. Whether the development is correct is
decided by the clean check of this file and of everything it imports, and by
readers of the definitions in `DVStatement`; a local compilation of this file
is not that check.
-/

noncomputable section

namespace FourTerm
namespace DX

/-- The statement of `DVStatement`, from `contacts_suffice` and
`sample_contacts`. -/
theorem four_term_bound : Claim := by
  obtain ⟨ε₀,hε₀,h⟩ := contacts_suffice (H := (10:ℝ)^150) le_rfl
  obtain ⟨A₀,hA⟩ := h ε₀ hε₀ le_rfl
  obtain ⟨D₀,hD⟩ := hA A₀ le_rfl
  exact hD D₀ le_rfl (sample_contacts _ _)

end DX
end FourTerm
