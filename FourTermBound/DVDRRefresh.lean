module

public import FourTermBound.DVDRResample

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local MeasureTheory Filter CX
namespace DR
variable {a m : ℕ} {i : Fin a} {x y r d L : ℝ}

open DT

variable {l : ℕ} {κ : ℝ} {V : Vec m → View a m}

variable {P : Vec m → Vec a} {K : Vec a → Measure (Vec m)}

theorem Resampling.refresh (H : Resampling V) : Refresh V := by
  intro g hg hb
  have hi : Integrable g (cubeLaw m) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z)
  have hw := H.whole hg hi
  have hv (x : Vec m) : Integrable (fun p : Vec a × Vec a => g ((V x).join p.2 p.1))
      ((cubeLaw a).prod (cubeLaw a)) := by
    have hm : Measurable (fun p : Vec a × Vec a => g ((V x).join p.2 p.1)) :=
      hg.comp ((V x).measurable.comp (measurable_snd.prodMk measurable_fst))
    exact (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _)
  rw [← hw.value,draws,integral_prod _ hw.finite]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => (integral_prod _ (hv x)).symm

structure Explicit (K : Vec a → Measure (Vec m)) (P : Vec m → Vec a)
    (l : ℕ) (κ : ℝ) extends Display K l κ where
  regular : Family V
  out : Correct V P
  slots : Resampling V

theorem Explicit.split (W : Explicit K P l κ) (hk : 0 < κ) (hl : 2 ≤ l)
    (hp : Measurable P) (hK : ∀ p, IsFiniteMeasure (K p)) :
    Disintegrates (cubeLaw m) P K :=
  W.toDisplay.disintegrates hk hl hp hK W.regular W.out W.slots.refresh

end DR
end FourTerm
