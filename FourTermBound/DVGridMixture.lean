module

public import FourTermBound.DVGridUnfolding

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DL.Reindex
open Matrix MeasureTheory FiberSum FiberSum.Cover Grid Smoothing
open scoped ENNReal

variable {γ β : Type} {a q : ℕ} {ι : Type} (e : γ ⊕ β ≃ Fin a)

variable [Fintype γ] {s : Finset (Pt a)}

def mixture (γ : Type) [Fintype γ] (s : Finset (Pt a)) : Measure ((γ → ℝ) × ↥s) :=
  (s.card:ℝ≥0∞)⁻¹ • (volume.restrict (cube γ)).prod (Measure.count (α:=↥s))

lemma cube_prob (γ : Type) [Fintype γ] : IsProbabilityMeasure (volume.restrict (cube γ)) :=
  ⟨by rw [Measure.restrict_apply_univ,cube_volume]⟩

lemma mixture_prob (γ : Type) [Fintype γ] (hs : s.Nonempty) :
    IsProbabilityMeasure (mixture γ s) := by
  constructor
  change (s.card:ℝ≥0∞)⁻¹ * ((volume.restrict (cube γ)).prod (Measure.count (α:=↥s))) Set.univ = 1
  have hh := Measure.prod_prod (μ:=volume.restrict (cube γ))
    (ν:=Measure.count (α:=↥s)) Set.univ Set.univ
  rw [Set.univ_prod_univ,Measure.restrict_apply_univ,cube_volume,one_mul] at hh
  rw [hh,show Measure.count (Set.univ : Set ↥s) = (s.card:ℝ≥0∞) by simp,
    ENNReal.inv_mul_cancel (by exact_mod_cast (card_pos.mpr hs).ne') (by simp)]

lemma mixed {g : Pt a → (γ → ℝ) → ℝ} {c L : ℝ}
    (hs : s.Nonempty) (hm : ∀ u, Measurable (g u)) (hb : ∀ u t, |g u t| ≤ L)
    (he : Expected (volume.restrict (cube γ)) (fun t => avg s fun u => g u t) c) :
    Expected (mixture γ s) (fun p => g p.2.val p.1) c := by
  let := cube_prob γ
  let := mixture_prob γ hs
  let f : (γ → ℝ) × ↥s → ℝ := fun p => g p.2.val p.1
  have hf : Measurable f := measurable_from_prod_countable_left fun u => hm u.val
  have hi {μ : Measure ((γ → ℝ) × ↥s)} [IsFiniteMeasure μ] : Integrable f μ :=
    Integrable.of_bound hf.aestronglyMeasurable L
      (Filter.Eventually.of_forall fun p => by rw [Real.norm_eq_abs]; exact hb _ _)
  refine ⟨hi,?_⟩
  change (∫ p, f p ∂mixture γ s) = _
  rw [mixture,integral_smul_measure,integral_prod _ hi,ENNReal.toReal_inv,ENNReal.toReal_natCast,
    smul_eq_mul,← he.value]
  simp_rw [integral_count]
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [avg,← sum_attach s (fun u => g u t),div_eq_inv_mul]
  rfl

end DL.Reindex
end FourTerm
