module

public import FourTermBound.AISeed

@[expose] public section

noncomputable section
namespace ShiftRoth.Pair.Optimize.Levels.Strong
open Finset Real
open scoped Classical

set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

variable {G : Type*} [Fintype G] [AddCommGroup G]
variable {h : G → ℝ} {b g : ℝ} {P A Y Z : Finset G}

/-- Keep contraction by *every* future smoothing during optimization.
This strengthens the maximum comparison of AI for the second claim in CZ (5). -/
structure Mixture (A : Finset G) (h : G → ℝ) : Prop extends Blend A h where
  squares : ∀ V : Finset G, (∑ x, smooth h V x ^ 2) ≤ ∑ x, smooth (mass A) V x ^ 2

lemma Mixture.start (ha : A.Nonempty) : Mixture A (mass A) :=
  ⟨Blend.start ha,fun _ => le_rfl⟩

lemma Mixture.renew (bh : Mixture A h) (hp : P.Nonempty) :
    Mixture A (Optimize.smooth h P) := by
  refine ⟨bh.toBlend.smooth hp,fun V => ?_⟩
  simp_rw [smooth_swap h P V]
  exact (contract _ hp).trans (bh.squares V)

lemma Mixture.transfer (bh : Mixture A h) (hp : P.Nonempty) (hb : 0 ≤ b)
    (V : Finset G) :
    self (smooth h V) b P ≤ b*∑ x, smooth (mass A) V x ^ 2 := by
  rw [self_sq]
  exact mul_le_mul_of_nonneg_left ((contract _ hp).trans (bh.squares V)) hb

end ShiftRoth.Pair.Optimize.Levels.Strong
