module

public import FourTermBound.DVXMidList

@[expose] public section

/-!
# The size of the list of middle maps

Written by Claude (step C7 for `SampleContacts`, part C7c). The list
`midList` is an image of a product of four finite sets, so its size is at
most the product of their sizes: the number of denominators, the number of
pivot frames of the given height, the number of choices of the partner
frequencies, and the number of label values. The four numbers are not
bounded further here.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

variable {n m' d k : ℕ}

/-- The size of the list of middle maps is at most the product of the sizes
of its four ranges. -/
theorem midList_card (F : Test d k) (gs : Orbit n d k) (K₀ : Vec d →ₗ[ℝ] Vec d) (Qm : ℕ)
    (xB : ℝ) (Xi : Finset (Fin n → ℝ)) (c₀ : Pt m') (labs : Finset (Pt m')) :
    (midList F gs K₀ Qm xB Xi c₀ labs).card ≤
      (Qm + 1) * ((good_frames_finite (d + k * (m' + 1)) xB).toFinset.card *
        (Xi.card ^ (d + k * (m' + 1)) * labs.card)) := by
  unfold midList
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [Finset.card_product,Finset.card_range,Finset.card_product,Finset.card_product,
    Fintype.card_piFinset,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

end DX
end FourTerm
