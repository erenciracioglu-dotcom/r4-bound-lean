module

public import FourTermBound.DVDeckRows
public import FourTermBound.DVDeckMix
public import FourTermBound.DVFiberPush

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

namespace Block
variable {γ : Type} [Fintype γ] [DecidableEq γ]

variable {M : Matrix γ γ ℝ} {v : α × γ → ℝ} {t : β × γ → ℝ}

omit [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ] in
lemma continuous_take (i : γ) : Continuous (fun u : α × γ → ℝ => take u i) :=
  continuous_pi fun _ => continuous_apply _

omit [DecidableEq α] in
theorem separate_action (hM : M.det ≠ 0) (x : α × γ → ℝ)
    {g : γ → (α → ℝ) → ℝ} (hg : ∀ i, Continuous (g i)) :
    (∫ v : α × γ → ℝ, ∏ i, g i (take (action M v + x) i)) =
      (|M.det|^Fintype.card α)⁻¹ * ∏ i, ∫ z, g i z := by
  let F := fun v : α × γ → ℝ => ∏ i, g i (take v i)
  have hc : Continuous F := by
    exact continuous_finsetProd _ fun i _ => (hg i).comp (continuous_take i)
  have hn : (copies α M).det ≠ 0 :=
    abs_pos.mp (by rw [copies_det]; exact pow_pos (abs_pos.mpr hM) _)
  have he := change_linear hn (H:=fun v => F (v+x)) (hc.comp (continuous_id.add continuous_const))
  simp_rw [copies_apply,copies_det] at he
  rw [integral_add_right_eq_self] at he
  exact he.trans (congrArg (_ * ·) (separate g))

end Block
end Cover
end FiberSum
end FourTerm
