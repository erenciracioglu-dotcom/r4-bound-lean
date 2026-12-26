module

public import FourTermBound.DVLongBands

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

namespace Segment
variable (J : Segment A b) (R : Drawn A)

variable {L : ℝ} {F : Vec A.longs → Pt A.longs → ℝ}

/-- Tests on long real and modular variables at fixed actual labels. -/
structure Hybrid (q : ℕ) (L : ℝ) (F : Vec n → Pt n → ℝ) : Prop where
  cap : ∀ x t, |F x t| ≤ 1
  meas : ∀ t, Measurable fun x => F x t
  cyclic : ∀ x, DQ.Cyclic q (F x)
  near : ∀ x y t r, 0 ≤ r → r ≤ 1 → (∀ i, |y i| ≤ 2) → (∀ i, |x i-y i| ≤ r) →
    |F x t - F y t| ≤ L*r

def ideal (F : Vec A.longs → Pt A.longs → ℝ) :=
  ∫ x, avg (J.raw R).inputs.support (F (J.bands.param x)) ∂cubeLaw A.longs

lemma band_meas : Measurable J.bands.param := by
  apply Measurable.of_eval
  intro i
  unfold Band.param
  fun_prop

lemma hybrid_marginal (hq : 0 < q) (hd : q ∣ cover p w) (hf : Hybrid q L F) :
    J.ideal R F = ∫ x, avg (DQ.cube A.longs q)
      (fun r => F (J.bands.param x) (J.indices.point r)) ∂cubeLaw A.longs := by
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => (J.raw R).marginal hq hd (hf.cyclic _)

theorem hybrid (hq : 0 < q) (hd : q ∣ cover p w) (hf : Hybrid q L F) (hm : J.mesh q ≤ 1) :
    |(avg J.indices.support fun r => F (atTime p r) r) - J.ideal R F| ≤
      A.longs*rounding p b q + L*J.mesh q := by
  rw [J.hybrid_marginal R hq hd hf,← J.indices.image_point,avg,
    card_image_of_injective _ J.indices.inj_point,sum_image J.indices.inj_point.injOn]
  apply J.indices.box.coupled hq J.length
    (fun k => F (atTime p (J.indices.point k)) (J.indices.point k)) (fun _ => hf.cap _ _)
    (fun x r => F (J.bands.param x) (J.indices.point r)) (fun _ =>
      (J.raw R).cyclic_index (hf.cyclic _))
  · unfold avg
    apply Integrable.div_const
    refine integrable_finsetSum _ fun r _ => ?_
    exact Integrable.of_bound ((hf.meas _).comp J.band_meas).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hf.cap _ _)
  intro x hx r hr
  exact hf.near _ _ _ _ (div_nonneg (by positivity) (time_pos p).le) hm
    (J.bands.range fun i => ⟨(hx i).1,(hx i).2.le⟩) (J.bin_close hq hr)

end Segment
end DN
end FourTerm
