module

public import FourTermBound.DVDRMix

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

namespace View
variable (V : View a m) {g : Vec m → ℝ} {p q t : Vec a}

lemma inner_meas (hg : Measurable g) :
    Measurable (fun w : Vec a × Vec a => V.value g w.2 w.1) := by
  have hs : Measurable (fun w : Vec a × Vec a => V.A.solve w.2 w.1) := by
    unfold Plane.solve
    fun_prop
  have ht : MeasurableSet {w : Vec a × Vec a | UnitBox (V.A.solve w.2 w.1)} := by
    simp only [in_box]
    exact hs measurableSet_Icc
  exact Measurable.ite ht (hg.comp (V.measurable.comp (hs.prodMk measurable_fst))) measurable_const

lemma individual (h : V.A.Good d) (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (t : Vec a) :
    Expected volume (fun p => V.A.jac * V.value g p t) (∫ s, g (V.join s t) ∂cubeLaw a) := by
  have hm : Measurable (fun p => V.value g p t) :=
    (V.inner_meas hg).comp ((measurable_const (a:=t)).prodMk measurable_id)
  have hm' : Measurable (fun s => g (V.join s t)) :=
    hg.comp (V.measurable.comp (measurable_id.prodMk (measurable_const (a:=t))))
  refine V.A.substitute h t hm
    ((integrable_const (1:ℝ)).mono' hm'.aestronglyMeasurable
      (Eventually.of_forall fun s => by rw [Real.norm_eq_abs]; exact hb _)) ?_
  intro s
  rw [value,V.A.solve_apply h]

lemma individual_avg (h : V.A.Good d) (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) (t : Vec a) :
    Averaged volume (fun p => V.A.jac * V.value g p t) (∫ s, g (V.join s t) ∂cubeLaw a) := by
  refine ⟨V.individual h hg hb t,?_⟩
  have h₁ := V.individual h (g:=fun _ => 1) measurable_const (by simp) t
  apply (integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) h₁.finite _).trans
  · rw [h₁.value]; simp
  apply Eventually.of_forall
  intro p
  dsimp only
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg V.A.jac_nonneg]
  apply mul_le_mul_of_nonneg_left _ V.A.jac_nonneg
  unfold value
  split
  · exact hb _
  exact abs_zero.le

theorem average (h : V.A.Good d) (hg : Measurable g) (hb : ∀ z, |g z| ≤ 1) :
    Averaged volume (V.read g)
      (∫ t, ∫ s, g (V.join s t) ∂cubeLaw a ∂cubeLaw a) := by
  have hv := mix (μ:=cubeLaw a) (ν:=volume) (F:=fun t p => V.A.jac * V.value g p t)
    (measurable_const.mul (V.inner_meas hg))
    (Eventually.of_forall fun t => V.individual_avg h hg hb t)
  simp only [integral_const_mul] at hv
  exact hv

end View
end DR
end FourTerm
