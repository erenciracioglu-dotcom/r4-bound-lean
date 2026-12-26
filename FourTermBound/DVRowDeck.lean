module

public import FourTermBound.DVStretchSplit
public import FourTermBound.DVQuadraticReal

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

def realInput := density (Stretch.adjust (R.unit 1) R.realBump)

lemma unit_one (i : Mono n) : 0 < R.unit 1 i :=
  div_pos (mul_pos one_pos (R.amount_pos i)) (R.length_pos i)

lemma realInput_cont (hp : 100 ≤ B p) : Continuous R.realInput :=
  Stretch.cont (R.unit 1) (R.shape hp le_rfl id)

lemma realInput_compact (hp : 100 ≤ B p) : HasCompactSupport R.realInput :=
  Stretch.compact R.unit_one (R.shape hp le_rfl id)

lemma realInput_nn (hp : 100 ≤ B p) (x : Mono n → ℝ) : 0 ≤ R.realInput x :=
  Stretch.nn R.unit_one (R.shape hp le_rfl id) x

lemma realInput_prob (hp : 100 ≤ B p) : (∫ x, R.realInput x) = 1 := by
  have hc : Continuous (density R.realBump) := (R.shape hp le_rfl id).prod_cont
  simp only [realInput,Stretch.shaped]
  rw [Stretch.change_units R.unit_one hc]
  exact (R.normalized hp id).total

namespace Valid
variable {R} (h : R.Valid e X b)
include h

theorem original : picked (slot h.inj) (quadratics X) R.realInput = R.realLaw h.inj X := by
  unfold realInput realLaw
  exact adjusted inferInstance (h.minor one_pos) R.unit_one (R.shape h.high h.size _)
    (R.shape h.high h.size _)

theorem using_pivot {o : Pos j ↪ Mono n} (ho : (left o (quadratics X)).det ≠ 0) :
    picked o (quadratics X) R.realInput = R.realLaw h.inj X :=
  (switch_pivot ho (nonsingular (h.minor one_pos)) (R.realInput_cont h.high)
    (R.realInput_compact h.high) (R.realInput_nn h.high)).trans h.original

end Valid
end CoeffRow
end DN
end FourTerm
