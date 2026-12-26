module

public import FourTermBound.DVXKeepSplit
public import FourTermBound.DVXFormReindex

@[expose] public section

/-!
# The frozen variables of a chart are its labels

Written by Claude (step C7 for `SampleContacts`, for the chart instance of
`window_product`). Section 2 of the DS note keeps the variables with a
property `keep` and freezes the others, after a renaming `frontEquiv keep`
that lists the kept ones first in an order that is not specified. For a
chart the kept variables are the first `a` coordinates (the long variables)
and the frozen ones are the last `c` coordinates (the labels). `frozenLabel`
numbers the frozen variables by the labels, with
`frontEquiv keep (natAdd _ t) = natAdd a (frozenLabel t)`. `blockEquiv`
carries such a numbering to the variables of a factor in a site block and a
frozen block, and `reindex_block` says how a factor is read after it: this
turns the middle factor of `window_product`, which takes the frozen
coordinates in the order of the renaming, into a factor that takes the
labels in the order of the chart.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

/-- The first `a` of `a + c` coordinates. -/
def isLong (a c : ℕ) : Fin (a + c) → Prop := fun i => (i : ℕ) < a

/-- The coordinates that are not among the first `a`, numbered by `Fin c`. -/
def labelSub (a c : ℕ) : {i : Fin (a + c) // ¬ isLong a c i} ≃ Fin c where
  toFun x := ⟨(x.1 : ℕ) - a, by
    have h1 := x.2
    have h2 := x.1.isLt
    unfold isLong at h1
    omega⟩
  invFun j := ⟨Fin.natAdd a j, by
    unfold isLong
    show ¬ a + (j : ℕ) < a
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Fin.ext
    have h1 := x.2
    unfold isLong at h1
    show a + ((x.1 : ℕ) - a) = (x.1 : ℕ)
    omega
  right_inv j := by
    apply Fin.ext
    show (a + (j : ℕ)) - a = (j : ℕ)
    omega

/-- The frozen variables of the renaming, numbered by the labels. -/
def frozenLabel (a c : ℕ) : Fin (frozenCount (isLong a c)) ≃ Fin c :=
  (Fintype.equivFin {i : Fin (a + c) // ¬ isLong a c i}).symm.trans (labelSub a c)

/-- A frozen variable of the renaming is the label with its number. -/
lemma frontEquiv_label (a c : ℕ) (t : Fin (frozenCount (isLong a c))) :
    frontEquiv (isLong a c) (Fin.natAdd (keptCount (isLong a c)) t) =
      Fin.natAdd a (frozenLabel a c t) := by
  have e : frontEquiv (isLong a c) (Fin.natAdd (keptCount (isLong a c)) t) =
      ((Fintype.equivFin {i : Fin (a + c) // ¬ isLong a c i}).symm t : Fin (a + c)) := by
    unfold frontEquiv
    rw [Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd,Equiv.trans_apply,
      Equiv.sumCongr_apply,Sum.map_inr,Equiv.sumCompl_apply_inr]
  rw [e]
  have h := congrArg Subtype.val ((labelSub a c).symm_apply_apply
    ((Fintype.equivFin {i : Fin (a + c) // ¬ isLong a c i}).symm t))
  exact h.symm

variable {n m' c d k : ℕ}

/-- A numbering of the second block, as a numbering of both blocks. -/
def blockEquiv (n : ℕ) (ρ : Fin m' ≃ Fin c) : Fin (n + m') ≃ Fin (n + c) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr (Equiv.refl (Fin n)) ρ).trans finSumFinEquiv)

lemma append_block (ρ : Fin m' ≃ Fin c) (u : Vec n) (w : Vec c) (j : Fin (n + m')) :
    Fin.append u w (blockEquiv n ρ j) = Fin.append u (fun t => w (ρ t)) j := by
  cases j using Fin.addCases with
  | left i => simp [blockEquiv]
  | right t => simp [blockEquiv]

/-- A factor in a site block and a frozen block, read with the frozen block
renumbered. -/
theorem reindex_block (Q : DS.Factor (n + m') d k) (ρ : Fin m' ≃ Fin c) (u : Vec n)
    (w : Vec c) :
    (reindexFactor Q (blockEquiv n ρ) (fun _ => 1)).eval (Fin.append u w) =
      Q.eval (Fin.append u (fun t => w (ρ t))) := by
  rw [reindexFactor_eval]
  congr 1
  funext j
  rw [one_mul,append_block]

end DX
end FourTerm
