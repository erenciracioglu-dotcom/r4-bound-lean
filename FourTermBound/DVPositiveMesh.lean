module

public import FourTermBound.DVMeshTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ} (X : (β → ℤ) → γ → ℝ)
  {F : Pt a → Vec a → ℝ≥0∞}

variable [DecidableEq γ]

theorem positive (hm : M.det ≠ 0) (hd : ∀ i, 0 < D i)
    (hq : 0 < q) (hp : ∀ x x', Matches q x x' → ∀ y, F x y = F x' y)
    (hf : ∀ u, Measurable (F u)) {G : Pt a → (γ → ℝ) → ℝ≥0∞}
    (hg : ∀ u, Measurable (G u)) (he : ∀ u t,
      G u t = ENNReal.ofReal (|M.det| * (∏ i, D i)⁻¹) * framed e D M X F u t) :
    (∑ u ∈ DQ.cube a q, ∫⁻ t in cube γ, G u t) =
    ∑ u ∈ DQ.cube a q, ∫⁻ z, shifted e D F u z := by
  let s := DQ.cube a q
  let c := ENNReal.ofReal (|M.det| * (∏ i, D i)⁻¹)
  let R := spread e D M X F
  have hs (t : γ → ℝ) : (∑ u ∈ s, G u t) = c * ∑ u ∈ s, R u t := by
    simp only [he,← mul_sum,frame_sum e X hq hp,s,c,R]
  have hr : ∀ u ∈ s, Measurable (R u) := fun u _ => spread_meas e X hf u
  rw [← lintegral_finsetSum s (fun u _ => hg u)]
  simp_rw [hs]
  rw [lintegral_const_mul' c _ ENNReal.ofReal_ne_top,lintegral_finsetSum s hr,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [shifted_integral e hd hf u]
  exact spread_integral e X hm hd hf u

end DL.Reindex
end FourTerm
