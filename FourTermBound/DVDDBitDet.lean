module

public import FourTermBound.DVDDBinary

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DD.Binary
variable {n k l : ℕ} {F : Pt n → ℝ → Prop} {D r : ℝ}
  {S : Finset (Pt n)} {Y : Fin k → Pt n} {ω : Fin k → ℝ}

open Matrix

lemma Free.det {Y : Fin n → Pt n} {ω : Fin n → ℝ} (h : Free F Y ω) :
    ((Matrix.of Y).det : ℤ) ≠ 0 := by
  let A := Matrix.of Y
  let f := Int.castRingHom (ZMod 2)
  have he : (f.mapMatrix A).det ≠ 0 := by
    rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.vecMul_injective_iff_isUnit,
      Matrix.vecMul_injective_iff]
    exact h.independent
  intro hc
  rw [← f.map_det,show A.det = 0 from hc,map_zero] at he
  exact he rfl

lemma Free.real {Y : Fin n → Pt n} {ω : Fin n → ℝ} (h : Free F Y ω) :
    (Matrix.of fun i j => (Y i j:ℝ)).det ≠ 0 := by
  change ((Int.castRingHom ℝ).mapMatrix (Matrix.of Y)).det ≠ 0
  rw [← RingHom.map_det,Int.coe_castRingHom]
  exact Int.cast_ne_zero.mpr h.det

end DD.Binary
end FourTerm
