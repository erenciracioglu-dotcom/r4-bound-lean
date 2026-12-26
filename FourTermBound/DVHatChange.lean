module

public import FourTermBound.DVHatProduct

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes.Hat
open Cubes.Count
variable {M j q : ℕ} {x y a b h r : ℝ} {k : ℤ}

variable {ι : Type} [Fintype ι] {β : Type} {U : Finset β} {f : ι → β → ℝ}

lemma tile_move {s t : ι → ZMod q} (hs : s = t) {X Y : ι → ℝ}
    (hxy : ∀ i, |X i-Y i| ≤ h) (u : ι → Label q) :
    ‖(tile M s X u:ℂ)-(tile M t Y u:ℂ)‖ ≤ Fintype.card ι*(2*M*h) := by
  subst t
  rw [tile,tile,Complex.ofReal_prod,Complex.ofReal_prod,← card_univ]
  have he (i) (x : ℝ) : ‖(basis M (s i) x (u i):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (positive _ _ _ _)]
    exact bounded _ _ _ _
  apply Series.product_move (fun i _ => he i _) (fun i _ => he i _)
  intro i _
  rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact (vary _ _ _ _ _).trans (mul_le_mul_of_nonneg_left (hxy i) (by positivity))

end Cubes.Hat
end FourTerm
