module

public import FourTermBound.DVPositiveMesh
public import FourTermBound.DVExpected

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

variable [Fintype γ] [Fintype β]

variable {D : β → ℝ} {M : Matrix γ γ ℝ} (X : (β → ℤ) → γ → ℝ)
  {F : Pt a → Vec a → ℝ≥0∞}

variable [DecidableEq γ]

variable {G : Pt a → (γ → ℝ) → ℝ} {R : Pt a → Vec a → ℝ}

lemma avg_split {α Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset α) {g : α → Ω → ℝ} (hg : ∀ u ∈ s, Integrable (g u) μ) :
    avg s (fun u => ∫ x, g u x ∂μ) =
    ((∑ u ∈ s, ∫⁻ x, ENNReal.ofReal (g u x) ∂μ).toReal -
     (∑ u ∈ s, ∫⁻ x, ENNReal.ofReal (-g u x) ∂μ).toReal) / s.card := by
  have hfg {f : Ω → ℝ} (h : Integrable f μ) :
      (∫⁻ x, ENNReal.ofReal (f x) ∂μ) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_ofReal_le_lintegral_eNorm _) h.hasFiniteIntegral).ne
  rw [avg,ENNReal.toReal_sum (fun u hu => hfg (hg u hu)),
    ENNReal.toReal_sum (fun u hu => hfg (f:=fun x => -g u x) (hg u hu).neg),← sum_sub_distrib]
  exact congrArg (fun x : ℝ => x / s.card) (sum_congr rfl fun u hu =>
    integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hg u hu))

def Trace (e : γ ⊕ β ≃ Fin a) (D : β → ℝ) (M : Matrix γ γ ℝ) (X : (β → ℤ) → γ → ℝ)
    (R : Pt a → Vec a → ℝ) (G : Pt a → (γ → ℝ) → ℝ) :=
  ∀ (c : ℝ) (u : Pt a) (t : γ → ℝ),
    ENNReal.ofReal (c * G u t) = ENNReal.ofReal (|M.det| * (∏ i, D i)⁻¹) *
      framed e D M X (fun m y => ENNReal.ofReal (c * R m y)) u t

theorem signed (hm : M.det ≠ 0) (hd : ∀ i, 0 < D i)
    (hq : 0 < q) (hp : ∀ x x', Matches q x x' → ∀ y, R x y = R x' y)
    (hf : ∀ u, Measurable (R u)) (hg : ∀ u, Measurable (G u))
    (he : Trace e D M X R G)
    (hk : ∀ u ∈ DQ.cube a q, Integrable (G u) (volume.restrict (cube γ)))
    (hi : ∀ u ∈ DQ.cube a q, Integrable (shifted e D R u)) :
    Expected (volume.restrict (cube γ)) (fun t => avg (DQ.cube a q) fun u => G u t)
      (avg (DQ.cube a q) fun u => ∫ z, shifted e D R u z) := by
  have h (c : ℝ) := positive e X hm hd hq
    (F:=fun m y => ENNReal.ofReal (c * R m y)) (G:=fun u t => ENNReal.ofReal (c * G u t))
    (fun x x' h y => by rw [hp _ _ h])
    (fun u => (measurable_const.mul (hf u)).ennreal_ofReal)
    (fun u => (measurable_const.mul (hg u)).ennreal_ofReal) (he c)
  have h₁ := h 1
  have h₂ := h (-1)
  simp only [one_mul,neg_one_mul,shifted,billet] at h₁ h₂
  have hh := Expected.mean (DQ.cube a q) fun u hu => Expected.start (hk u hu)
  rw [avg_split _ hk] at hh
  rw [avg_split _ hi]
  simp only [shifted,billet,h₁,h₂] at hh ⊢
  exact hh

end DL.Reindex
end FourTerm
