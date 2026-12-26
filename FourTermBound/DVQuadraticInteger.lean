module

public import FourTermBound.DVQuadraticBudget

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

/-- The scaled probability G on a single large integer axis. -/
def discrete (Y : ℝ) (X : Table n j) (z : Pos j → ℤ) :=
  Y^Fintype.card (Pos j) * Split.event (quadratics X) (R.unit Y) (R.atoms Y) z

def smooth (he : Function.Injective e) (Y : ℝ) (X : Table n j) :=
  solution (slot he) (R.unit Y) (R.atoms Y)
    (Split.core (slot he) (quadratics X) (R.unit Y) Y)
    (flank (slot he) (quadratics X) (R.unit Y) Y)

namespace Valid
variable {R} (h : R.Valid e X b)
include h

theorem smooth_cap (hw : R.Wide Y) (hf : R.Fixed X X') (z : Pos j → ℝ) :
    |R.smooth h.inj Y X' z| ≤ exp (b^8) := by
  rw [smooth,← R.same_core h.chosen h.inj hf]
  exact ((h.ready hw).cap z).trans h.cost_cap

theorem smooth_lip (hw : R.Wide Y) (hf : R.Fixed X X') (hr : 0 ≤ r)
    (hz : ∀ i, |z i-z' i| ≤ r) :
    |R.smooth h.inj Y X' z - R.smooth h.inj Y X' z'| ≤ exp (b^8)*r := by
  rw [smooth,← R.same_core h.chosen h.inj hf]
  exact ((h.ready hw).lip hr hz).trans (mul_le_mul_of_nonneg_right h.cost hr)

theorem integer (hw : R.Wide Y) (hx' : R.Fits X') (hf : R.Fixed X X') (z : Pos j → ℤ) :
    ∃ ε : ℝ, |ε| ≤ exp (-(b^90)) ∧
      R.discrete Y X z =
        if z ∈ (square (rows X)).range then
          (square (rows X)).range.index * (R.smooth h.inj Y X' (FiberSum.target Y z)+ε)
        else 0 := by
  have ht := h.ready hw
  obtain ⟨ε,hε,he⟩ := ht.compare
    (N:=flank (slot h.inj) (quadratics X') (R.unit Y) Y)
    (fun i k => R.small_change h.fits hx' hf ht.output_scale i (incl _ k)) z
  rw [quad_range,R.same_core h.chosen h.inj hf] at he
  exact ⟨ε,hε.trans h.error,he⟩

end Valid
end CoeffRow
end DN
end FourTerm
