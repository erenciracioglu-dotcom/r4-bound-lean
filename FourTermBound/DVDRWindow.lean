module

public import FourTermBound.DVCXSlice
public import FourTermBound.DVRawLip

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

def intervalLaw : Measure ℝ := volume.restrict (Set.Icc 0 1)

instance interval_prob : IsProbabilityMeasure intervalLaw where
  measure_univ := by rw [intervalLaw,Measure.restrict_apply_univ]; simp

lemma marginal (i : Fin a) :
    MeasurePreserving (fun x : Vec a => x i) (cubeLaw a) intervalLaw := by
  rw [cube_pi]
  exact measurePreserving_eval (α:=fun _ => ℝ) (fun _ => intervalLaw) i

def window (i : Fin a) (x r : ℝ) : Set (Vec a) :=
  (fun z => z i) ⁻¹' Set.Icc (x-r) (x+r)

lemma window_meas (i : Fin a) (x r : ℝ) : MeasurableSet (window i x r) :=
  (measurable_pi_apply i) measurableSet_Icc

lemma window_mem {z : Vec a} (h : |z i - x| ≤ r) : z ∈ window i x r := by
  change x-r ≤ z i ∧ z i ≤ x+r
  constructor <;> linarith only [abs_le.mp h]

lemma window_mass (i : Fin a) (x : ℝ) (hr : 0 ≤ r) :
    (cubeLaw a).real (window i x r) ≤ 2*r := by
  unfold window
  rw [measureReal_def,(marginal i).measure_preimage measurableSet_Icc.nullMeasurableSet,
    intervalLaw,Measure.restrict_apply measurableSet_Icc]
  apply (measureReal_mono Set.inter_subset_left isCompact_Icc.measure_lt_top.ne).trans
  rw [Real.volume_real_Icc]
  exact max_le (by linarith only) (by positivity)

lemma windows_mass (b : Fin a → ℝ) (hr : 0 ≤ r) :
    (cubeLaw a).real (⋃ i, window i (b i) r) ≤ a*(2*r) := by
  apply (measureReal_iUnion_fintype_le _).trans
  simpa using sum_le_sum (s:=univ) (fun i _ => window_mass i (b i) hr)

end DR
end FourTerm
