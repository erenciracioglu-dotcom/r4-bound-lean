module

public import FourTermBound.DVXKeepFactor

@[expose] public section

/-!
# A renaming that brings chosen variables to the front

Written by Claude (step C4 for `SampleContacts`). The kept variables of
`KeptFactors` are the first `m` after a renaming `σ`. For any property of
the variables there is such a renaming with exactly the variables having
the property in front.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

variable {N : ℕ} (keep : Fin N → Prop)

/-- The number of variables with the property. -/
abbrev keptCount : ℕ := Fintype.card {i : Fin N // keep i}

/-- The number of variables without the property. -/
abbrev frozenCount : ℕ := Fintype.card {i : Fin N // ¬ keep i}

/-- A renaming of the variables with those having the property in front. -/
def frontEquiv : Fin (keptCount keep + frozenCount keep) ≃ Fin N :=
  finSumFinEquiv.symm.trans
    ((Equiv.sumCongr (Fintype.equivFin {i : Fin N // keep i}).symm
      (Fintype.equivFin {i : Fin N // ¬ keep i}).symm).trans (Equiv.sumCompl keep))

lemma frontEquiv_front (j : Fin (keptCount keep)) :
    keep (frontEquiv keep (Fin.castAdd (frozenCount keep) j)) := by
  have e : frontEquiv keep (Fin.castAdd (frozenCount keep) j) =
      ((Fintype.equivFin {i : Fin N // keep i}).symm j : Fin N) := by
    unfold frontEquiv
    rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_castAdd,Equiv.trans_apply,
      Equiv.sumCongr_apply,Sum.map_inl,Equiv.sumCompl_apply_inl]
  rw [e]
  exact ((Fintype.equivFin {i : Fin N // keep i}).symm j).property

lemma frontEquiv_back (j : Fin (frozenCount keep)) :
    ¬ keep (frontEquiv keep (Fin.natAdd (keptCount keep) j)) := by
  have e : frontEquiv keep (Fin.natAdd (keptCount keep) j) =
      ((Fintype.equivFin {i : Fin N // ¬ keep i}).symm j : Fin N) := by
    unfold frontEquiv
    rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.trans_apply,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
  rw [e]
  exact ((Fintype.equivFin {i : Fin N // ¬ keep i}).symm j).property

lemma keptCount_le : keptCount keep ≤ N := by
  have h := Fintype.card_subtype_le keep
  rwa [Fintype.card_fin] at h

end DX
end FourTerm
