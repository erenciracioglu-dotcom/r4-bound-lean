module

public import FourTermBound.DVDeckBundle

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

variable {f : γ → (α → ℝ) → (β → ℝ) → ℝ}

omit [Fintype α] [DecidableEq α] [DecidableEq γ] in
lemma act_cont (M : Matrix γ γ ℝ) : Continuous (action (α:=α) M) := by
  unfold action
  fun_prop

omit [Fintype α] [DecidableEq α] in
lemma act_inv (hM : M.det ≠ 0) (v : α × γ → ℝ) :
    action M⁻¹ (action M v) = v := by
  funext p
  change (M⁻¹.mulVec (M.mulVec fun i => v (p.1,i))) p.2 = _
  rw [mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hM),one_mulVec]

omit [Fintype α] [DecidableEq α] [Fintype β] in
theorem bundle_compact (hM : M.det ≠ 0) (x : α × γ → ℝ) (u : β × γ → ℝ)
    (hk : ∀ i, HasCompactSupport (Function.uncurry (f i))) :
    HasCompactSupport (Function.uncurry (bundle M x u f)) := by
  let r := fun a : γ → (α → ℝ) × (β → ℝ) =>
    (action M⁻¹ ((fun p => (a p.2).1 p.1) - x),
     action M⁻¹ ((fun p => (a p.2).2 p.1) - u))
  have hr : Continuous r := by
    apply Continuous.prodMk
    · exact (act_cont _).comp (by fun_prop)
    exact (act_cont _).comp (by fun_prop)
  apply HasCompactSupport.of_support_subset_isCompact
    ((isCompact_univ_pi fun i => (hk i).isCompact).image hr)
  rintro ⟨v,t⟩ h
  refine ⟨fun i => (residual M v x i,residual M t u i),Set.mem_univ_pi.mpr fun i => ?_,?_⟩
  · apply subset_tsupport
    intro he
    apply h
    exact prod_eq_zero (mem_univ i) he
  change (action M⁻¹ (action M v+x-x),action M⁻¹ (action M t+u-u)) = (v,t)
  rw [add_sub_cancel_right,add_sub_cancel_right,act_inv hM,act_inv hM]

end Block
end Cover
end FiberSum
end FourTerm
