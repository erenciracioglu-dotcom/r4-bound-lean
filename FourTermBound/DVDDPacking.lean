module

public import FourTermBound.DVDDDiscrete
public import FourTermBound.DVDDParityPoint
public import FourTermBound.DVDDFloorLift
public import FourTermBound.DVDDBitDet
public import FourTermBound.DVDDFromPacking

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing
namespace DD
variable {d k m n f q D N : ℕ} {b r L B : ℝ} {I J : Box} {u : Pt k}
  {x y : Vec d} {G : Law d 1} {T : Vec d → ℂ}

open DH DI.Sample
variable {X : Line J.n d} {Z : Pt J.n → ℝ} {φ : Vec d → ℂ}

namespace Binary
variable {s : ℝ} {t : Pt m} {p : Pt d}

lemma pack_lift (x : Pt (m+d)) :
    Volume.pack (lift m d x) = asReal x := by
  ext i
  cases i using Fin.addCases with
  | left i => rw [Volume.left]; rfl
  | right i => rw [Volume.right]; rfl

lemma Free.family {Y : Fin (J.n+d) → Pt (J.n+d)} {ω : Vec (J.n+d)}
    (h : Free (fits J X) Y ω) : Volume.Family J X (lift J.n d ∘ Y) ω := by
  refine ⟨fun i => ⟨_,_,rfl⟩,?_,h.pos,h.small⟩
  unfold Volume.vol Volume.rows
  simp only [Function.comp_apply,pack_lift]
  exact h.real

end Binary

theorem packing : Packing := by
  intro J d X
  obtain ⟨r,hp,hr⟩ := Binary.discrete J X
  have hn := (card_pos.mp J.card_pos).image (Binary.round_down X)
  obtain ⟨Y,ω,h,he⟩ := Binary.full (Binary.shrink J X) hp hr hn
    (Binary.diameter J X) (Binary.all_bits J X)
  rw [card_image_of_injective _ (Binary.injective X),mul_comm] at he
  exact ⟨_,_,h.family,he⟩

theorem geometry (D : ℕ) : Geometry D := packing.geometry D

end DD
end FourTerm
