module

public import FourTermBound.DVXDiffSlice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

variable {m : ℕ}

/-- A function within `ε₁` of a combination, with weights of total at most
`W`, of functions of the class `DiffHull m L ε`. A test on a two-step space
has this form: it is close to a combination of its vertical components. -/
def MixHull (m : ℕ) (W L ε ε₁ : ℝ) (A : Pt m → ℂ) : Prop :=
  ∃ (N : ℕ) (w : Fin N → ℂ) (T : Fin N → Pt m → ℂ),
    (∑ j, ‖w j‖) ≤ W ∧ (∀ j, DiffHull m L ε (T j)) ∧
      ∀ z, ‖A z - ∑ j, w j * T j z‖ ≤ ε₁

/-- The slice estimate for the class `MixHull`. -/
theorem mix_slice (V : Progressions m) (F : Pt m → ℝ) {M W L ε ε₁ : ℝ} {A : Pt m → ℂ}
    (hM : 0 ≤ M) (hF : ∀ v ∈ V.support, |F v| ≤ M) (hA : MixHull m W L ε ε₁ A) :
    ‖cavg V.support (fun v => (F v : ℂ) * A v)‖ ≤
      W * (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε)) + M * ε₁ := by
  obtain ⟨N,w,T,hw,hT,hε⟩ := hA
  have hoR : 0 ≤ octRoot V F := Real.sqrt_nonneg _
  have hr : 0 ≤ Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε) :=
    add_nonneg (mul_nonneg (Real.sqrt_nonneg _) hoR) (mul_nonneg hM (Real.sqrt_nonneg _))
  have he : ∀ v, (F v : ℂ) * A v =
      (∑ j, w j * ((F v : ℂ) * T j v)) + (F v : ℂ) * (A v - ∑ j, w j * T j v) := by
    intro v
    have e1 : ∑ j, w j * ((F v : ℂ) * T j v) = (F v : ℂ) * ∑ j, w j * T j v := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    rw [e1]
    ring
  have hs : cavg V.support (fun v => ∑ j, w j * ((F v : ℂ) * T j v)) =
      ∑ j, w j * cavg V.support (fun v => (F v : ℂ) * T j v) :=
    cavg_sum V.support univ w (fun j v => (F v : ℂ) * T j v)
  rw [cavg.congr (fun v _ => he v),cavg.add,hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ j, w j * cavg V.support (fun v => (F v : ℂ) * T j v)‖
        ≤ ∑ j, ‖w j * cavg V.support (fun v => (F v : ℂ) * T j v)‖ := norm_sum_le _ _
      _ ≤ ∑ j, ‖w j‖ * (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε)) :=
          sum_le_sum fun j _ => by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (diff_slice V F hM hF (hT j)) (norm_nonneg _)
      _ = (∑ j, ‖w j‖) * (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε)) :=
          (sum_mul _ _ _).symm
      _ ≤ W * (Real.sqrt L * octRoot V F + M * Real.sqrt ((2:ℝ)^m * ε)) :=
          mul_le_mul_of_nonneg_right hw hr
  · refine cavg.norm_le V.present fun v hv => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hF v hv) (hε v) (norm_nonneg _) hM

end DX
end FourTerm
