module

public import FourTermBound.DVXQuadFloor
public import FourTermBound.DVExpandFrame
public import FourTermBound.DVProductGrowth

@[expose] public section

/-!
# The range of the image of the rounded constant

Written by Claude (step C7 for `SampleContacts`, part C7b, the bounds). The
fourth part of the left factor of a window is the image of the rounded
constant under the stacked inserted map (`stack_constFract`): its horizontal
part is `K₀` at `q` times a vector of fractional parts and its central part
is a vector of fractional polynomials at the frozen variables. Both are
bounded here: the first by the size of `K₀` and of `q`, the second by
`quadFract_bound` and the size of the frozen variables.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid

namespace DX

variable {d k m' : ℕ}

/-- The image of the rounded constant is in the range `2 * L + 2 * Lz`. -/
theorem const_range {K₀ : Vec d →ₗ[ℝ] Vec d} {L Lz : ℝ} {q : ℕ} (hk : DH.Param K₀ L)
    (hL : 0 ≤ L) (hq : (q:ℝ) ≤ exp L) (Qf : Fin k → Quad m') (θ₀ : Vec d) (z : Pt m')
    (hz : 1 + ∑ s, |(z s : ℝ)| ≤ exp Lz) :
    Phase.InRange ((K₀ ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ₀ i)),
      fun i => quadFract (Qf i) z) : Signal.Pair d k) (2*L + 2*Lz) := by
  have hs : 0 ≤ ∑ s, |(z s : ℝ)| := Finset.sum_nonneg fun s _ => abs_nonneg _
  have hLz : 0 ≤ Lz := one_le_exp_iff.mp (by linarith only [hz,hs])
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  have hu : Bounded ((q:ℝ) • fun i => Int.fract ((q:ℝ)⁻¹ * θ₀ i)) (q:ℝ) := by
    intro i
    have h0 := Int.fract_nonneg ((q:ℝ)⁻¹ * θ₀ i)
    have h1 := (Int.fract_lt_one ((q:ℝ)⁻¹ * θ₀ i)).le
    show |(q:ℝ) * Int.fract ((q:ℝ)⁻¹ * θ₀ i)| ≤ (q:ℝ)
    rw [abs_of_nonneg (mul_nonneg hq0 h0)]
    exact mul_le_of_le_one_right hq0 h1
  have h1 := hk.size _ (q:ℝ) hq0 hu
  show Bounded _ (exp (2*L + 2*Lz)) ∧ Bounded _ (exp (2*L + 2*Lz))
  constructor
  · intro i
    apply (h1 i).trans
    calc exp L * (q:ℝ) ≤ exp L * exp L := mul_le_mul_of_nonneg_left hq (exp_pos L).le
      _ = exp (2*L) := by
        rw [← exp_add]
        congr 1
        ring
      _ ≤ exp (2*L + 2*Lz) := exp_le_exp.mpr (by linarith only [hLz])
  · intro j
    apply (quadFract_bound (Qf j) z).trans
    calc (1 + ∑ s, |(z s : ℝ)|)^2 ≤ (exp Lz)^2 :=
          pow_le_pow_left₀ (by linarith only [hs]) hz 2
      _ = exp (2*Lz) := by
        rw [show 2*Lz = Lz + Lz by ring,exp_add]
        ring
      _ ≤ exp (2*L + 2*Lz) := exp_le_exp.mpr (by linarith only [hL])

end DX
end FourTerm
