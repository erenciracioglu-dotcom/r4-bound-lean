module

public import FourTermBound.DVInsertFamily
public import FourTermBound.DVClipRotation

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

open Fejer Fourier
variable {W : β → Test 0 k} {θ : β → Vec k} {u : Pt k}

lemma integrate (f : β → Vec k → ℂ) (h : ∀ i ∈ s, Integral.finite (f i)) :
    Integral.take (fun z => cavg s fun i => f i z) = cavg s (fun i => Integral.take (f i)) := by
  simp only [cavg,div_eq_mul_inv]
  rw [Integral.mul_right _ (Integral.finite.sum h),Integral.sum h]

def component (a : β → ℝ) (θ : β → Vec k) (u : Pt k) (i : β) :=
  (a i:ℂ) * wave (rowValue u (θ i))

def sampleMode (s : Finset β) (a : β → ℝ) (W : β → Test 0 k)
    (θ : β → Vec k) (u : Pt k) (z : Vec k) :=
  cavg s fun i => component a θ u i * (W i).F 0 z

lemma spectrum_le (s : Finset β) (a : β → ℝ) (W : β → Test 0 k)
    (θ : β → Vec k) (u : Pt k) (b : ℝ) :
    ‖cavg s (spectrum b a W θ u)‖ ≤
      ‖Integral.take (fun z => character u z * sampleMode s a W θ u (-z))‖ := by
  let f := fun i z => component a θ u i * raw (W i) u 0 z
  have hf (i) (_ : i ∈ s) : Integral.finite (f i) :=
    (Integral.finite.const _).mul (raw_bounded _ _ _)
  have he (z : Vec k) : character u z * sampleMode s a W θ u (-z) =
      cavg s (fun i => f i z) := by
    rw [sampleMode,← cavg.mul]
    apply cavg.congr
    intro i _
    unfold f raw
    ring
  let w := weight (points (order b) k) u
  have hw : ‖(w:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by unfold w weight; positivity)]
    exact weight_le _ _
  have hg : cavg s (spectrum b a W θ u) = (w:ℂ) * cavg s (fun i => Integral.take (f i)) := by
    rw [← cavg.mul]
    apply cavg.congr
    intro i _
    unfold f spectrum mode coef
    rw [Integral.mul _ (raw_bounded _ _ _)]
    unfold component w
    ring
  simp only [he,integrate f hf,hg,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hw

theorem read_mode (hu : u ∈ important b s a W θ) :
    ∃ z : Vec k, Bounded z 1 ∧ tiny b k/2 < ‖sampleMode s a W θ u z‖ := by
  have hl : tiny b k ≤ ‖cavg s (spectrum b a W θ u)‖ := (mem_filter.mp hu).2
  by_contra! h
  have hc : ‖Integral.take (fun z => character u z * sampleMode s a W θ u (-z))‖ ≤
      tiny b k/2 := by
    apply Integral.cap
    intro z
    obtain ⟨v,hv⟩ := floor_reduce (-z)
    have he : sampleMode s a W θ u (-z + asReal v) = sampleMode s a W θ u (-z) := by
      apply cavg.congr
      intro i _
      rw [integral]
    rw [norm_mul,character,wave.norm,one_mul,← he]
    exact h _ hv
  have hr : 0 < tiny b k := exp_pos _
  linarith only [hr,hl.trans ((spectrum_le s a W θ u b).trans hc)]

end Signal
end FourTerm
