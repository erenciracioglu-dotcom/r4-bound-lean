module

public import FourTermBound.DVCentered

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

variable {α : Type} {a : ℕ} {r : ℝ}
open scoped ENNReal

lemma cube_mass (hr : 0 ≤ r) :
    volume.real (Set.Icc (0:Vec a) (fun _ => r)) = r^a := by
  simp [measureReal_def,Real.volume_Icc_pi,ENNReal.toReal_pow,ENNReal.toReal_ofReal hr]

lemma shifted_mean (s : Finset α) (z : α → Vec a) (g : α → ℝ)
    {D : Vec a → ℝ} (hD : Integrable D volume) :
    Expected volume (fun y => avg s fun i => g i * D (z i + y))
      (avg s g * ∫ y, D y) := by
  rw [← avg.mul_right]
  apply Expected.mean s (g:=fun i y => g i * D (z i + y))
  intro i _
  exact Expected.mul _ ⟨(measurePreserving_add_left volume (z i)).integrable_comp_of_integrable hD,
    integral_add_left_eq_self D _⟩

lemma integrate_moves (s : Finset α) (z : α → Vec a) {g : α → ℝ}
    (hg : ∀ i, 0 ≤ g i) {D : Vec a → ℝ} (hd : ∀ y, 0 ≤ D y) (hD : Integrable D volume)
    (hr : 0 ≤ r) {L : ℝ} (h : ∀ y : Vec a, Bounded y r →
      L ≤ avg s (fun i => g i * D (z i + y))) :
    r^a * L ≤ avg s g * ∫ y, D y := by
  let W := Set.Icc (0:Vec a) (fun _ => r)
  have hw : MeasurableSet W := measurableSet_Icc
  have hc : Integrable (W.indicator (fun _ => L)) volume :=
    (integrable_indicator_iff hw).mpr (integrableOn_const isCompact_Icc.measure_lt_top.ne)
  have he := shifted_mean s z g hD
  have hl (y : Vec a) : W.indicator (fun _ => L) y ≤ avg s (fun i => g i * D (z i + y)) := by
    by_cases hy : y ∈ W
    · rw [Set.indicator_of_mem hy]
      apply h
      intro i
      rw [abs_of_nonneg (hy.1 i)]
      exact hy.2 i
    rw [Set.indicator_of_notMem hy]
    exact avg.nonneg fun i _ => mul_nonneg (hg i) (hd _)
  have hx := integral_mono hc he.finite hl
  rwa [he.value,integral_indicator_const _ hw,cube_mass hr,smul_eq_mul] at hx

end DT
end FourTerm
