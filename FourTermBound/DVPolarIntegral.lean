module

public import FourTermBound.DVCoeffRegular
public import FourTermBound.DVCubeAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open MeasureTheory Grid
open scoped NNReal ENNReal
variable {κ : Type} [Fintype κ] {d : ℕ} {W : Kernel d}
  {D : ℕ} {b : ℝ} {f : Space W κ → ℝ}

lemma near_by_dist (X Y : Space W κ) (D : ℕ) : congruent D X Y (dist X Y) := by
  intro s t j
  refine ⟨0,?_⟩
  rw [Int.cast_zero,mul_zero,sub_zero,← Real.dist_eq]
  exact (dist_le_pi_dist _ _ j).trans ((dist_le_pi_dist _ _ t).trans
    (dist_le_pi_dist X.val Y.val s))

lemma Profile.cont (h : Profile f D b) : Continuous f := by
  have hh : LipschitzWith (⟨exp b,(exp_pos b).le⟩:ℝ≥0) f := by
    apply LipschitzWith.of_dist_le_mul
    intro X Y
    rw [Real.dist_eq]
    exact h.lip _ _ _ dist_nonneg (near_by_dist X Y D)
  exact hh.continuous

lemma Profile.translate_integrable (h : Profile f D b) (ν : Measure (Space W κ))
    [IsProbabilityMeasure ν] (X : Space W κ) : Integrable (fun Z => f (X+Z)) ν := by
  apply (integrable_const (exp b)).mono' (h.cont.comp
    (continuous_const.add continuous_id)).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun Z => by
    change ‖f (X+Z)‖ ≤ exp b
    rw [Real.norm_eq_abs,abs_of_nonneg (h.cap _).1]
    exact (h.cap _).2

theorem Profile.mean_of_lintegral (h : Profile f D b) {ν : Measure (Space W κ)}
    [IsProbabilityMeasure ν] {X : Space W κ} {v : ℝ≥0∞}
    (he : (∫⁻ Z, ENNReal.ofReal (f (X+Z)) ∂ν) = v) :
    Expected ν (fun Z => f (X+Z)) v.toReal := by
  have hi := h.translate_integrable ν X
  exact ⟨hi,(integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall fun _ => (h.cap _).1) hi.aestronglyMeasurable).trans
      (congrArg ENNReal.toReal he)⟩

lemma read_cont (w : κ → ℤ) :
    Continuous (fun Z : Space W κ => readAt Z.val w) := by
  apply continuous_pi
  intro i
  apply continuous_finsetSum
  intro s _
  apply continuous_finsetSum
  intro t _
  exact continuous_const.mul ((continuous_apply i).comp ((continuous_apply t).comp
    ((continuous_apply s).comp continuous_subtype_val)))

end DM
end FourTerm
