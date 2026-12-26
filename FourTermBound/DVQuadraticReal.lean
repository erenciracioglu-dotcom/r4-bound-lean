module

public import FourTermBound.DVQuadraticInteger
public import FourTermBound.DVIntegerFiber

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

variable {z z' : Pos j → ℝ} {r : ℝ}

/-- Density for an output in W, in units of the chart width. -/
def realLaw (he : Function.Injective e) (X : Table n j) :=
  output (Split.core (slot he) (quadratics X) (R.unit 1) 1)
    (flank (slot he) (quadratics X) (R.unit 1) 1)
    (R.realBump ∘ slot he) (R.realBump ∘ incl (slot he))

namespace Valid
variable {R} (h : R.Valid e X b)
include h

lemma real_nonneg (X' : Table n j) (z : Pos j → ℝ) : 0 ≤ R.realLaw h.inj X' z :=
  output_nonneg (R.shape h.high h.size _) (R.shape h.high h.size _) _

lemma integral_real (hf : R.Fixed X X') : (∫ z, R.realLaw h.inj X' z) = 1 := by
  rw [realLaw,← R.same_core h.chosen h.inj hf]
  exact (h.minor one_pos).total (R.shape h.high h.size _) (R.shape h.high h.size _)
    (R.normalized h.high _) (R.normalized h.high _)

theorem real_cap (hf : R.Fixed X X') (z : Pos j → ℝ) :
    |R.realLaw h.inj X' z| ≤ exp (b^8) := by
  rw [realLaw,← R.same_core h.chosen h.inj hf]
  apply le_trans _ h.cost_cap
  exact (h.minor one_pos).output_cap (R.shape h.high h.size _) (R.shape h.high h.size _)
    (R.normalized h.high _) _

theorem real_lip (hf : R.Fixed X X') (hr : 0 ≤ r)
    (hz : ∀ i, |z i-z' i| ≤ r) :
    |R.realLaw h.inj X' z - R.realLaw h.inj X' z'| ≤ exp (b^8)*r := by
  rw [realLaw,← R.same_core h.chosen h.inj hf]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.cost hr)
  exact (h.minor one_pos).output_lip (R.shape h.high h.size _) (R.shape h.high h.size _)
    (R.normalized h.high _) hr hz

theorem real_change (hx' : R.Fits X') (hf : R.Fixed X X') (z : Pos j → ℝ) :
    |R.realLaw h.inj X z - R.realLaw h.inj X' z| ≤ exp (-(b^90)) := by
  rw [realLaw,realLaw,← R.same_core h.chosen h.inj hf]
  apply le_trans _ h.real_error
  exact (h.minor one_pos).output_delete (R.shape h.high h.size _) (R.shape h.high h.size _)
    (R.normalized h.high _) (mul_nonneg (by norm_num) (exp_pos _).le)
    (fun i k => R.small_change h.fits hx' hf one_pos i (incl _ k)) z

end Valid
end CoeffRow
end DN
end FourTerm
