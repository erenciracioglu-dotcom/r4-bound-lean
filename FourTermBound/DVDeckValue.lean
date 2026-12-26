module

public import FourTermBound.DVDeckBundle
public import FourTermBound.DVDeckSeparate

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


lemma slice_cont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {G : X → Y → ℝ}
    (hc : Continuous (Function.uncurry G)) (x : X) : Continuous (G x) := by
  have ht : Continuous (fun t : Y => (x,t)) := continuous_const.prodMk continuous_id
  exact hc.comp ht

theorem bundle_value (hA : A.det ≠ 0) (B : Matrix α β ℤ) (hM : M.det ≠ 0)
    (x : α × γ → ℝ) (u : β × γ → ℝ) (hf : ∀ i, Continuous (Function.uncurry (f i)))
    (y : α × γ → ℝ) :
    value (wide γ A) (wide γ B) (bundle M x u f) y =
      (|M.det| ^ Fintype.card β)⁻¹ *
        ∏ i, value A B (f i) (residual M y (mapOut (wide γ A) (wide γ B) x u) i) := by
  let z := residual M y (mapOut (wide γ A) (wide γ B) x u)
  let g := fun i => plane A B (f i) (z i)
  have hg (i) : Continuous (g i) :=
    slice_cont (G:=plane A B (f i)) (plane_cont A B (hf i)) (z i)
  have he := separate_action hM u hg
  simp only [value,bundled_plane hA,det,Int.natAbs_pow,Nat.cast_pow]
  change _ * (∫ t, ∏ i, g i (take (action M t + u) i)) = _
  rw [he,prod_mul_distrib,prod_const,card_univ,inv_pow]
  exact mul_left_comm _ _ _

end Block
end Cover
end FiberSum
end FourTerm
