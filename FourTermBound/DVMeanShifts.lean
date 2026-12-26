module

public import FourTermBound.DVPolarIntegral
public import FourTermBound.DVExpectedRatio

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open MeasureTheory Grid
variable {κ α : Type} [Fintype κ] {d D : ℕ} {W : Kernel d} {b m : ℝ}
  {f : Space W κ → ℝ} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
  {R : α → Space W κ}

def averagedShifts (ν : Measure α) (R : α → Space W κ) (f : Space W κ → ℝ)
    (X : Space W κ) := ∫ a, f (X+R a) ∂ν

lemma Profile.integrable_comp (hf : Profile f D b) (hR : Continuous R) :
    Integrable (fun a => f (R a)) ν := by
  apply (integrable_const (exp b)).mono' (hf.cont.comp hR).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun a => by
    change ‖f (R a)‖ ≤ exp b
    rw [Real.norm_eq_abs,abs_of_nonneg (hf.cap _).1]
    exact (hf.cap _).2

lemma Profile.shift_integral (hf : Profile f D b) (hR : Continuous R) (X : Space W κ) :
    Expected ν (fun a => f (X+R a)) (averagedShifts ν R f X) :=
  ⟨hf.integrable_comp (continuous_const.add hR),rfl⟩

variable [SecondCountableTopology α]

theorem ShiftMean.average_shifts (hm : ShiftMean f m) (hf : Profile f D b) (hR : Continuous R) :
    ShiftMean (averagedShifts ν R f) m := by
  obtain ⟨μ,hμ,h⟩ := hm
  refine ⟨μ,hμ,fun X => ?_⟩
  have hi : Integrable (Function.uncurry (fun Y a => f (X+Y+R a))) (μ.prod ν) :=
    hf.integrable_comp (R:=fun u : Space W κ × α => X+u.1+R u.2)
      ((continuous_const.add continuous_fst).add (hR.comp continuous_snd))
  refine ⟨hi.integral_prod_left,?_⟩
  unfold averagedShifts
  rw [integral_integral_swap (f:=fun Y a => f (X+Y+R a)) hi]
  simp_rw [show ∀ a Y, X+Y+R a = X+R a+Y from fun a Y => add_right_comm _ _ _,
    fun a => (h (X+R a)).value]
  rw [integral_const,probReal_univ,one_smul]

end DM
end FourTerm
