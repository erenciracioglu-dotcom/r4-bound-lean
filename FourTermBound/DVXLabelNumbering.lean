module

public import FourTermBound.DVIntPolys

@[expose] public section

/-!
# The numbering of Astra's labels by the coordinates of a sample

Written by Claude (step C7 for `SampleContacts`, part a3 of the plan in the
work log). The right factor of the raw form of statement 4 has numerators
that are lines and quadrics over the index type `DQ.Args a s l` (long
variables, small labels, large labels), evaluated at `DQ.args r u v`, where
`r`, `u`, `v` are read off a sample `y` with `a + (l + s)` coordinates: the
long variables first, then the large labels, then the small labels (this is
the order in `Mark.atSample`). `labelEquiv` is the numbering of the index
type by the coordinates for which evaluation at `y` along the numbering is
evaluation at `DQ.args r u v`.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX

/-- The numbering of the labels by the coordinates: long variables, then
large labels, then small labels. -/
def labelEquiv (a s l : ℕ) : DQ.Args a s l ≃ Fin (a + (l + s)) :=
  (Equiv.sumCongr (Equiv.refl (Fin a))
    ((Equiv.sumComm (Fin s) (Fin l)).trans finSumFinEquiv)).trans finSumFinEquiv

lemma labelEquiv_long (a s l : ℕ) (i : Fin a) :
    labelEquiv a s l (Sum.inl i) = Fin.castAdd (l + s) i := rfl

lemma labelEquiv_small (a s l : ℕ) (i : Fin s) :
    labelEquiv a s l (Sum.inr (Sum.inl i)) = Fin.natAdd a (Fin.natAdd l i) := rfl

lemma labelEquiv_large (a s l : ℕ) (i : Fin l) :
    labelEquiv a s l (Sum.inr (Sum.inr i)) = Fin.natAdd a (Fin.castAdd s i) := rfl

/-- Evaluation at a sample along the numbering is evaluation at Astra's
arguments read off the sample. -/
lemma labelEquiv_args (a s l : ℕ) (y : Pt (a + (l + s))) :
    (fun r => y (labelEquiv a s l r)) =
      DQ.args (fun i : Fin a => y (Fin.castAdd (l + s) i))
        (fun i : Fin s => y (Fin.natAdd a (Fin.natAdd l i)))
        (fun i : Fin l => y (Fin.natAdd a (Fin.castAdd s i))) := by
  funext r
  rcases r with (i|i|i)
  · rfl
  · rfl
  · rfl

end DX
end FourTerm
