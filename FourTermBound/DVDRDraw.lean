module

public import FourTermBound.DVDRExtract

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

abbrev Pool (m a : ℕ) := Vec m × Vec a × Vec a
abbrev Slots (m a : ℕ) := Fin m ⊕ Fin a ⊕ Fin a

def draws (m a : ℕ) := (cubeLaw m).prod ((cubeLaw a).prod (cubeLaw a))

instance draws_prob : IsProbabilityMeasure (draws m a) := by unfold draws; infer_instance

def draw (v : Fin m ↪ Slots m a) (x : Pool m a) : Vec m :=
  fun j => Sum.elim x.1 (Sum.elim x.2.1 x.2.2) (v j)

lemma draw_preserving (v : Fin m ↪ Slots m a) :
    MeasurePreserving (draw v) (draws m a) (cubeLaw m) := by
  have hi : MeasurePreserving (@id (Vec m)) (uniform (Fin m)) (uniform (Fin m)) :=
    ⟨measurable_id,Measure.map_id⟩
  rw [draws,uniform_fin,uniform_fin]
  have hf := uniform_pair (ι:=Fin a) (κ:=Fin a)
  exact (extract_law v v.injective).comp (uniform_pair.comp (hi.prod hf))

lemma draw_integral {f : Vec m → ℝ} (hf : Measurable f) (v : Fin m ↪ Slots m a) :
    (∫ x, f (draw v x) ∂draws m a) = ∫ y, f y ∂cubeLaw m := by
  have hp := draw_preserving v
  rw [← integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable,hp.map_eq]

lemma draw_int {f : Vec m → ℝ} (hf : Measurable f) (hi : Integrable f (cubeLaw m))
    (v : Fin m ↪ Slots m a) : Integrable (fun x => f (draw v x)) (draws m a) := by
  have hp := draw_preserving v
  change Integrable (f ∘ draw v) _
  rw [← integrable_map_measure hf.aestronglyMeasurable hp.measurable.aemeasurable,hp.map_eq]
  exact hi

end DR
end FourTerm
