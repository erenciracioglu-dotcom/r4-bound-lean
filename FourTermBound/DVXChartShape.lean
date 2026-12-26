module

public import FourTermBound.DVXFrozenLabels

@[expose] public section

/-!
# The frozen coordinates of a chart as labels

Written by Claude (step C7 for `SampleContacts`, for the chart instance of
`window_product`). For the renaming `frontEquiv (isLong a c)` of section 2
of the DS note, the frozen coordinates of a point are its last `c`
coordinates read through `frozenLabel` (`frozen_labels`). So the middle
factor of `window_product`, which takes the frozen coordinates in the order
of the renaming, becomes after `reindexFactor` a factor in the site and the
last coordinates of the point in their own order (`middle_reindex`), and
these last coordinates are the labels of the two short groups in the order
of the raw form (`label_split`).
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

variable {n d k : ℕ}

/-- The frozen coordinates of a point, in the order of the renaming, are its
last coordinates read through the numbering by labels. -/
lemma frozen_labels (a c : ℕ) (y : Pt (a + c)) :
    (fun t => y (frontEquiv (isLong a c) (Fin.natAdd (keptCount (isLong a c)) t))) =
      fun t => y (Fin.natAdd a (frozenLabel a c t)) := by
  funext t
  rw [frontEquiv_label]

/-- A factor in the site and the frozen coordinates of the renaming, read in
the site and the last coordinates of the point. -/
theorem middle_reindex (a c : ℕ) (Em : DS.Factor (n + frozenCount (isLong a c)) d k)
    (u : Vec n) (y : Pt (a + c)) :
    (reindexFactor Em (blockEquiv n (frozenLabel a c)) (fun _ => 1)).eval
        (Fin.append u (asReal (fun j : Fin c => y (Fin.natAdd a j)))) =
      Em.eval (Fin.append u (asReal (fun t =>
        y (frontEquiv (isLong a c) (Fin.natAdd (keptCount (isLong a c)) t))))) := by
  rw [reindex_block,frozen_labels a c y]
  rfl

/-- The last `l + s` coordinates of a point as the labels of the two short
groups. -/
lemma label_split (a l s : ℕ) (y : Pt (a + (l + s))) :
    asReal (fun j : Fin (l + s) => y (Fin.natAdd a j)) =
      Fin.append (asReal (fun i : Fin l => y (Fin.natAdd a (Fin.castAdd s i))))
        (asReal (fun i : Fin s => y (Fin.natAdd a (Fin.natAdd l i)))) := by
  funext j
  cases j using Fin.addCases with
  | left i => simp [asReal]
  | right i => simp [asReal]

end DX
end FourTerm
