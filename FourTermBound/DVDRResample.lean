module

public import FourTermBound.DVDRDraw
public import FourTermBound.DVDRSplit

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

/-- Finite choice of the positions to replace. Each draw uses distinct
slots, and all possible replacements keep the selection unchanged. -/
structure Resampling (V : Vec m → View a m) where
  ι : Type
  finite : Fintype ι
  label : Vec m → ι
  meas : ∀ j, MeasurableSet {x | label x = j}
  slots : ι → Fin m ↪ Slots m a
  stable : ∀ j x, label (draw (slots j) x) = label x.1
  eval : ∀ x, UnitBox x → ∀ s t, (V x).join s t = draw (slots (label x)) (x,t,s)

namespace Resampling
variable (H : Resampling V) {g : Vec m → ℝ}
attribute [local instance] Resampling.finite

def part (g : Vec m → ℝ) (j : H.ι) := {x | H.label x = j}.indicator g

lemma restore (g : Vec m → ℝ) (x : Vec m) : ∑ j, H.part g j x = g x := by
  rw [sum_eq_single_of_mem (H.label x) (mem_univ _)]
  · exact Set.indicator_of_mem rfl _
  intro j _ hj
  exact Set.indicator_of_notMem (Ne.symm hj) _

lemma restore_draw (g : Vec m → ℝ) (x : Pool m a) (hx : UnitBox x.1) :
    ∑ j, H.part g j (draw (H.slots j) x) = g ((V x.1).join x.2.2 x.2.1) := by
  rw [sum_eq_single_of_mem (H.label x.1) (mem_univ _)]
  · rw [H.eval x.1 hx]
    exact Set.indicator_of_mem (H.stable _ _) _
  intro j _ hj
  exact Set.indicator_of_notMem (fun he => hj ((H.stable j x).symm.trans he).symm) _

include H in
lemma whole (hg : Measurable g) (hi : Integrable g (cubeLaw m)) :
    Expected (draws m a) (fun x => g ((V x.1).join x.2.2 x.2.1)) (∫ z, g z ∂cubeLaw m) := by
  have hm (j : H.ι) : Measurable (H.part g j) := hg.indicator (H.meas j)
  have hh (j : H.ι) : Integrable (H.part g j) (cubeLaw m) := hi.indicator (H.meas j)
  have ht (j : H.ι) := draw_int (hm j) (hh j) (H.slots j)
  have he : (fun x => ∑ j, H.part g j (draw (H.slots j) x)) =ᵐ[draws m a]
      fun x => g ((V x.1).join x.2.2 x.2.1) := by
    have hp : MeasurePreserving Prod.fst (draws m a) (cubeLaw m) := measurePreserving_fst
    exact (hp.quasiMeasurePreserving.ae ae_box).mono fun x hx => H.restore_draw g x hx
  refine ⟨(integrable_finsetSum _ (fun j _ => ht j)).congr he,?_⟩
  rw [← integral_congr_ae he,integral_finsetSum _ (fun j _ => ht j)]
  simp_rw [fun j => draw_integral (hm j) (H.slots j)]
  rw [← integral_finsetSum _ (fun j _ => hh j)]
  simp_rw [H.restore]

end Resampling
end DR
end FourTerm
