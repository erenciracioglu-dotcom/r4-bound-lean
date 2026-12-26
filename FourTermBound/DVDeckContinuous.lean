module

public import FourTermBound.DVDeckJacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set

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

variable {v : α → ℝ} {u t : β → ℝ} {F : (α → ℝ) → (β → ℝ) → ℝ≥0∞}

variable {f : (α → ℝ) → (β → ℝ) → ℝ} {g : (α → ℝ) → ℝ}

def plane (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (f : (α → ℝ) → (β → ℝ) → ℝ) (y : α → ℝ) (t : β → ℝ) :=
  f (solve (real A) (real B) y t) t

def value (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (f : (α → ℝ) → (β → ℝ) → ℝ) (y : α → ℝ) :=
  (A.det.natAbs:ℝ)⁻¹ * ∫ t, plane A B f y t

lemma plane_cont (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hf : Continuous (Function.uncurry f)) :
    Continuous (Function.uncurry (plane A B f)) := by
  have hc : Continuous (fun p : (α → ℝ) × (β → ℝ) => solve (real A) (real B) p.1 p.2) :=
    continuous_const.matrix_mulVec (continuous_fst.sub (continuous_const.matrix_mulVec continuous_snd))
  exact hf.comp (hc.prodMk continuous_snd)

lemma support_plane (A : Matrix α α ℤ) (B : Matrix α β ℤ) (y : α → ℝ) :
    Function.support (plane A B f y) ⊆ Prod.snd '' tsupport (Function.uncurry f) := by
  intro t ht
  exact ⟨(solve (real A) (real B) y t,t),subset_tsupport _ ht,rfl⟩

lemma value_cont (A : Matrix α α ℤ) (B : Matrix α β ℤ)
    (hf : Continuous (Function.uncurry f)) (hk : HasCompactSupport (Function.uncurry f)) :
    Continuous (value A B f) := by
  refine continuous_const.mul (continuousOn_univ.mp ?_)
  refine continuousOn_integral_of_compact_support (hk.isCompact.image continuous_snd)
    (plane_cont A B hf).continuousOn ?_
  intro y t _ ht
  exact Classical.byContradiction fun he => ht (support_plane A B y he)

lemma value_ofReal (hA : A.det ≠ 0) (B : Matrix α β ℤ)
    (hf : Continuous (Function.uncurry f)) (hk : HasCompactSupport (Function.uncurry f))
    (hn : ∀ v t, 0 ≤ f v t) (y : α → ℝ) :
    ENNReal.ofReal (value A B f y) = pushed A B (fun v t => ENNReal.ofReal (f v t)) y := by
  have hi : Integrable (plane A B f y) :=
    ((plane_cont _ _ hf).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hk.isCompact.image continuous_snd)
        (support_plane A B y))
  have hj : 0 < (A.det.natAbs:ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hA
  rw [value, ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_inv_of_pos hj,
    ENNReal.ofReal_natCast,ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall
      fun t => hn _ t)]
  rfl

end Cover
end FiberSum
end FourTerm
