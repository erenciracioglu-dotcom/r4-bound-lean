module

public import FourTermBound.DVDOSpatialFactor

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

open DT

variable {A : Chart p w U}

namespace LiftLaw
open Cubes Cubes.Count FiberSum FiberSum.Split Matrix
variable (call : Call p C δ w t I f U) {j : ℕ}
  {D : Products p A.a (DS.rest p A.a)} {hj : j ≤ 3} {X : Table A.total j}
  {x : LongTable A j} {y : ActualTable A j} {V : Progressions A.total}

variable {Z Z' : Table I.n j} {r : ℝ}

variable {q : ℕ} {e : Assign A j q} {m₀ : Assign A j (modulus x)}
  {Φ : Table A.total j → A.Coeff → ℝ} {g : Face j → Pt I.n → ℂ}

variable {y₀ : ActualTable A j}

variable {F : ActualTable A j → Table I.n j → ℝ} {W : Table I.n j → ℝ}

/-- Bounds on the coefficient density after the exact actual-axis
factor has been separated. Only values on spatial cubes are used. -/
structure Envelope (A : Chart p w U) (b : ℝ) (q : ℕ) (W : Table I.n j → ℝ) : Prop where
  cap : ∀ Z ∈ siteCubes I j, |W Z| ≤ exp (b^20)
  support : ∀ Z ∈ siteCubes I j, W Z ≠ 0 → ∀ s, innerSite A (site (I:=I) Z s)
  lip : ∀ Z ∈ siteCubes I j, ∀ Z' ∈ siteCubes I j,
    (∀ s, here A (site (I:=I) Z s)) → (∀ s, here A (site (I:=I) Z' s)) →
    (∀ s, matchesAt A q (site (I:=I) Z s) (site (I:=I) Z' s)) →
    ∀ h, 0 ≤ h →
    (∀ s i, |normalizedError A (site (I:=I) Z s) i-normalizedError A (site (I:=I) Z' s) i| ≤ h) →
    |W Z-W Z'| ≤ exp (b^30)*h

/-- For a fixed good long tuple and a fixed attained assignment,
F is the coefficient weight with the actual-axis term removed,
W its approximation independent of the actual tuple. -/
structure Projection (call : Call p C δ w t I f U) (V : Progressions A.total) (b : ℝ)
    (Φ : Table A.total j → A.Coeff → ℝ) (x : LongTable A j) (y₀ : ActualTable A j)
    (F : ActualTable A j → Table I.n j → ℝ) (W : Table I.n j → ℝ) : Prop where
  regular : Envelope A b (modulus x) W
  close : ∀ y ∈ cubes j (actual (A:=A) V), pattern x y = pattern x y₀ →
    ∀ Z ∈ siteCubes I j, |F y Z-W Z| ≤ exp (-(b^60))
  support : ∀ y ∈ cubes j (actual (A:=A) V), pattern x y = pattern x y₀ →
    ∀ Z ∈ siteCubes I j, F y Z ≠ 0 → ∀ s, innerSite A (site (I:=I) Z s)
  read : ∀ y ∈ cubes j (actual (A:=A) V), pattern x y = pattern x y₀ →
    ∀ u ∈ (A.prior call).nodes,
      let Z := siteTable (combine x y) u
      Φ (combine x y) (A.coefficients call u) = F y Z * ‖outputAtoms A (observed A Z) y‖

def combined (hj : j ≤ 3) (x : LongTable A j) (y₀ : ActualTable A j)
    (W : Table I.n j → ℝ) (Z : Table I.n j) : ℂ :=
  ↑(spatialWeight hj x y₀ Z * W Z)

lemma shift_cost (hb : 100 ≤ b) {i k : ℕ} (h : i < k) :
    exp (b^i) + exp (b^i) ≤ exp (b^k) := by
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp (b^i) by
    linarith only [one_le_pow₀ (show 1 ≤ b by linarith only [hb]) (n:=i),add_one_le_exp (b^i)])
    (exp_pos _).le).trans
  exact two_cost hb h h

lemma product_lip (hb : 100 ≤ b) {a b' c d : ℝ} (ha : |a| ≤ exp (b^14))
    (hd : |d| ≤ exp (b^20)) (hr : 0 ≤ r)
    (he : |a-c| ≤ exp (b^16)*r) (hf : |b'-d| ≤ exp (b^30)*r) :
    |a*b'-c*d| ≤ exp (b^35)*r := by
  rw [show a*b'-c*d = a*(b'-d)+(a-c)*d by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul ha hf (abs_nonneg _) (exp_pos _).le)
    (mul_le_mul he hd (abs_nonneg _) (by positivity))).trans
  rw [← mul_assoc,mul_right_comm (exp (b^16)) r,← add_mul]
  apply mul_le_mul_of_nonneg_right _ hr
  exact (add_le_add (two_cost hb (by decide : 14 < 31) (by decide : 30 < 31))
    (two_cost hb (by decide : 16 < 31) (by decide : 20 < 31))).trans (shift_cost hb (by decide))

end LiftLaw
end DN
end FourTerm
