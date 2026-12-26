module

public import FourTermBound.DVOutputOrder

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace Products
variable (D : Products p a l) (J : Band b l)

variable (h : RealSize p a) (hb : B p ≤ b)

variable {b' : ℝ} (L : Band b' l) (hl : B p ≤ b') {g : Vec l → ℝ}
  (hg : Measurable g) (hc : ∀ x, |g x| ≤ 1) {s : Set (Vec a)} (hs : MeasurableSet s)


open Filter


theorem submass (hs : L.region ⊆ J.region) (y : Vec a) :
    L.content * D.massAt L h hl y ≤
      D.insertAt J h hb (L.region.indicator (fun _ => 1)) y := by
  let := D.is_finite J h hb y
  have ht := tendsto_integral_of_dominated_convergence
    (μ:=D.measureAt J h hb y) (F:=fun k t => L.around k (J.param t))
    (f:=fun t => L.region.indicator (fun _ => (1:ℝ)) (J.param t)) (fun _ => (1:ℝ))
    (fun k => ((L.around_cont k).comp J.param_cont).aestronglyMeasurable)
    (integrable_const _) (fun k => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs,Band.around,abs_of_nonneg (clip_cap _).1]
      exact (clip_cap _).2)
    (Eventually.of_forall fun t => L.around_limit (J.param t))
  exact ge_of_tendsto (ht.const_mul J.content) (Eventually.of_forall
    fun k => D.positive_order J h hb L hl hs k y)

lemma sum_parts {ι : Type} (s : Finset ι) (L : ι → Band b' l)
    (sub : ∀ i ∈ s, (L i).region ⊆ J.region) (y : Vec a) (c : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ c i) (F : Vec l → ℝ)
    (hi : Integrable (fun t => F (J.param t)) (D.measureAt J h hb y))
    (hw : ∀ x ∈ J.region, (∑ i ∈ s, (L i).region.indicator (fun _ => c i) x) ≤ F x) :
    ∑ i ∈ s, c i * ((L i).content * D.massAt (L i) h hl y) ≤ D.insertAt J h hb F y := by
  let := D.is_finite J h hb y
  let g := fun i => (L i).region.indicator (fun _ => (1:ℝ))
  have ht : ∀ i ∈ s, Integrable (fun t => c i * g i (J.param t)) (D.measureAt J h hb y) := by
    intro i _
    apply Integrable.const_mul
    apply Integrable.of_bound ((measurable_const.indicator (L i).region_meas).comp
      J.param_cont.measurable).aestronglyMeasurable 1
    filter_upwards with t
    change ‖g i (J.param t)‖ ≤ _
    unfold g Set.indicator
    split <;> simp
  apply (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (D.submass J h hb (L i) hl (sub i hi) y) (hn i hi)).trans
  unfold insertAt
  simp_rw [mul_left_comm (c _) J.content]
  rw [← mul_sum]
  apply mul_le_mul_of_nonneg_left _ J.content_pos.le
  simp_rw [← integral_const_mul (c _)]
  rw [← integral_finsetSum s ht]
  apply integral_mono_ae (integrable_finsetSum _ ht) hi
  filter_upwards [D.band_inside J h hb y] with t ht
  apply le_trans _ (hw _ ((J.param_mem t).mpr ht))
  apply sum_le_sum
  intro i _
  simp only [g,Set.indicator]
  split <;> simp

end Products
end DN
end FourTerm
