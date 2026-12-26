module

public import FourTermBound.DVShiftAverage
public import FourTermBound.DVCoeffRegular

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open MeasureTheory
namespace Expected
variable {α β : Type} [MeasurableSpace α] {ν : Measure α}

variable {f g : α → ℝ} {x y : ℝ}

lemma subtract (h : Expected ν f x) (k : Expected ν g y) :
    Expected ν (fun i => f i - g i) (x-y) :=
  ⟨h.finite.sub k.finite,by rw [integral_sub h.finite k.finite,h.value,k.value]⟩

variable [IsProbabilityMeasure ν]

lemma bound_diff (h : Expected ν f x) (k : Expected ν g y) {r : ℝ}
    (he : ∀ i, |f i-g i| ≤ r) : |x-y| ≤ r := by
  simpa only [sub_zero] using
    (h.subtract k).close_to (c:=0) (r:=r) (fun i => by simpa only [sub_zero] using he i)

lemma ratio_mean {r : ℝ} (h : Expected ν (fun i => f i*g i) x)
    (hg : Integrable g ν) (hp : ∀ i, 0 < g i)
    (he : ∀ i, |g i-1| ≤ r) (hf : ∀ i, |f i| ≤ 1) :
    Integrable f ν ∧ |(∫ i, f i ∂ν) - x| ≤ r := by
  have hm : AEMeasurable f ν := by
    have eq : f = (fun i => f i * g i) / g := by
      funext i
      exact (mul_div_cancel_right₀ _ (hp i).ne').symm
    exact eq.symm ▸ (h.finite.aemeasurable.div hg.aemeasurable)
  have hi := (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun i => by rw [Real.norm_eq_abs]; exact hf i)
  refine ⟨hi,(start hi).bound_diff h ?_⟩
  intro i
  rw [abs_sub_comm,← mul_sub_one,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (hf i)).trans (he i)

end Expected

namespace DM
variable {α κ : Type} [MeasurableSpace α] {ν : Measure α} [IsProbabilityMeasure ν]
  {d D : ℕ} {W : Kernel d} {b : ℝ} {F : α → Space W κ → ℝ} {f : Space W κ → ℝ}

theorem profile_mean (hf : ∀ X, Expected ν (fun i => F i X) (f X))
    (hF : ∀ i, Profile (F i) D b) : Profile f D b := by
  constructor
  · intro X
    have hh := hf X
    have he := integral_mono hh.finite (integrable_const (exp b))
      (fun i => ((hF i).cap X).2)
    rw [integral_const,probReal_univ,one_smul,hh.value] at he
    refine ⟨?_,he⟩
    rw [← hh.value]
    exact integral_nonneg fun i => ((hF i).cap X).1
  intro X Y r hr h
  exact (hf X).bound_diff (hf Y) fun i => (hF i).lip X Y r hr h

end DM
end FourTerm
