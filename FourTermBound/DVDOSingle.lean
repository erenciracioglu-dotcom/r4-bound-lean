module

public import FourTermBound.DVDODelete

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

include call in
lemma row_budget (A : Chart p w U) (hb : B p ≤ b) (hE : b^100 ≤ E p) :
    exp ((83+12*Fintype.card (Var A.total))*(2*b^11))*sigma p ≤ exp (-(b^90)) := by
  have hh := A.big.trans hb
  have ht : (A.total:ℝ) ≤ b := (A.parameters.dim call).trans hb
  have hp : 0 < b := by linarith only [hh]
  rw [sigma,← exp_add,exp_le_exp,Fintype.card_option,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  have hc : 83+12*((A.total:ℝ)+1) ≤ 13*b := by linarith only [ht,hh]
  have hm := mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ 2*b^11)
  linarith only [hm,hE,power_step hh (by decide : 12 < 90),power_step hh (by decide : 90 < 100),
    pow_nonneg hp.le 90]

include call in
theorem row_cap (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (i : Fin I.n) (z : Var j → ℝ) :
    |rowDensity hj x i z| ≤ exp (b^12) := by
  have hr := A.prepared call hb hx ((good_iff hj D b x y).mpr h) i
  unfold rowDensity
  rw [← pivot_fix hj x y]
  apply (hr.cap z).trans
  apply exp_monotone
  linarith only [power_step (A.big.trans hb) (by decide : 11 < 12),
    pow_nonneg (by linarith only [hb,A.big] : 0 ≤ b) 11]

include call in
theorem row_lip (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (i : Fin I.n) {r : ℝ} (hr : 0 ≤ r) {z z' : Var j → ℝ}
    (hz : ∀ i, |z i-z' i| ≤ r) :
    |rowDensity hj x i z-rowDensity hj x i z'| ≤ exp (b^13)*r := by
  have he := A.prepared call hb hx ((good_iff hj D b x y).mpr h) i
  simp only [rowDensity,← pivot_fix hj x y]
  apply (he.lip hr hz).trans
  apply mul_le_mul_of_nonneg_right _ hr
  rw [exp_le_exp]
  linarith only [power_step (A.big.trans hb) (by decide : 11 < 12),
    power_step (A.big.trans hb) (by decide : 12 < 13),
    pow_nonneg (by linarith only [hb,A.big] : 0 ≤ b) 11]

def siteWeight (hj : j ≤ 3) (x : LongTable A j) (Z : Table I.n j) :=
  ∏ i, rowDensity hj x i (FiberSum.target (I.H i) (Z i))

def spatialProb (X : Table A.total j) (Z : Table I.n j) :=
  ∏ i, rowProb X i (Z i)

include call in
lemma weight_cap (hb : B p ≤ b) (hx : In (rows (combine x y)) A.box.sites)
    (h : passes D hj b x) (Z : Table I.n j) :
    |siteWeight hj x Z| ≤ exp (b^13) := by
  unfold siteWeight
  apply (FiberSum.cost (a:=b^12) (fun i _ => row_cap call hb hx h i _)).trans
  rw [card_univ,Fintype.card_fin,exp_le_exp,show b^13 = b*b^12 by ring]
  exact mul_le_mul_of_nonneg_right (call.dimension.trans hb) (pow_nonneg (by linarith only [A.big,hb] : 0 ≤ b) 12)

end LiftLaw
end DN
end FourTerm
