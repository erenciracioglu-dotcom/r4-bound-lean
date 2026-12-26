module

public import FourTermBound.DVDeckTiling

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace FiberSum
open Matrix
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
  {A : Matrix α α ℤ} {B : Matrix α β ℤ} {z : α → ℤ} {x : β → ℤ}

namespace Cover
open MeasureTheory
open scoped ENNReal
variable {s : Finset (β → ℤ)} {w : α → ℤ}

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

def mix (s : Finset (β → ℤ)) (a : (β → ℝ) × ↥s) := a.1 + lift a.2.val

def law (s : Finset (β → ℤ)) : Measure (β → ℝ) :=
  ((s.card:ℝ≥0∞)⁻¹ • (volume.restrict (cube β)).prod (Measure.count (α:=↥s))).map (mix s)

lemma mix_meas (s : Finset (β → ℤ)) : Measurable (mix s) :=
  measurable_fst.add ((measurable_of_countable (fun x : ↥s => lift x.val)).comp measurable_snd)

omit [Fintype β] in
lemma count (s : Finset (β → ℤ)) :
    (Measure.count (α:=↥s)) Set.univ = (s.card:ℝ≥0∞) := by
  simp

lemma law_prob (hs : 0 < s.card) : IsProbabilityMeasure (law s) := by
  constructor
  rw [law,Measure.map_apply (mix_meas s) MeasurableSet.univ,Set.preimage_univ]
  change (s.card:ℝ≥0∞)⁻¹ * ((volume.restrict (cube β)).prod (Measure.count (α:=↥s))) Set.univ = 1
  have hh := Measure.prod_prod (μ:=volume.restrict (cube β))
    (ν:=Measure.count (α:=↥s)) Set.univ Set.univ
  rw [Set.univ_prod_univ,Measure.restrict_apply MeasurableSet.univ,Set.univ_inter,
    cube_volume,count,one_mul] at hh
  rw [hh,ENNReal.inv_mul_cancel (by exact_mod_cast hs.ne') (by simp)]

lemma law_formula (s : Finset (β → ℤ)) {g : (β → ℝ) → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ v, g v ∂law s) = (s.card:ℝ≥0∞)⁻¹ * ∫⁻ u in cube β, ∑' r : ↥s, g (u+lift r.val) := by
  rw [law,lintegral_map hg (mix_meas s),lintegral_smul_measure,smul_eq_mul,
    lintegral_prod (fun a => g (mix s a)) (hg.comp (mix_meas s)).aemeasurable]
  simp_rw [lintegral_count]
  rfl

omit [DecidableEq α] in
lemma wrap_meas (hF : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (wrap F)) := by
  unfold Function.uncurry wrap
  apply Measurable.tsum
  intro i
  exact hF.comp ((measurable_fst.add measurable_const).prodMk (measurable_snd.add measurable_const))

lemma correction_cont (A : Matrix α α ℤ) (B : Matrix α β ℤ) : Continuous (correction A B) :=
  continuous_const.matrix_mulVec (continuous_const.sub (continuous_const.matrix_mulVec continuous_id))

lemma shift_meas (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hF : Measurable (Function.uncurry F)) (v : α → ℝ) (t : β → ℝ) :
    Measurable (shift A B F v t) := by
  have hm : Measurable (fun u : β → ℝ => (v+correction A B u,t+u)) :=
    ((measurable_const.add (correction_cont A B).measurable).prodMk
      (measurable_const.add measurable_id))
  change Measurable ((Function.uncurry (wrap F)) ∘ (fun u => (v+correction A B u,t+u)))
  exact (wrap_meas hF).comp hm

end Cover
end FiberSum
end FourTerm
