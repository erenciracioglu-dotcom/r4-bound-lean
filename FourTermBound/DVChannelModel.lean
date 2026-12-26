module

public import FourTermBound.DVChannelPrice
public import FourTermBound.DVOmittedWeight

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


variable {i : Fin A.a} {Y : ℝ}

namespace Kinds
variable (G : Kinds A) 

def shape (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (Z : Table I.n j) (i : Fin A.a) :=
  match G.kind i with
  | none => realMass i D hj x 0 (outputWord A i Z)
  | some Y => largeShape i D hj Y x (outputWord A i Z)

def model (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) (i : Fin A.a) :=
  G.fee x y Z i * G.shape D hj x Z i

/-- The exact factor of (4) belonging to i, including the deck test
and index on a real coordinate. The discrete factor is already scaled. -/
def exactMass (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) (Z : Table I.n j) (i : Fin A.a) :=
  match G.kind i with
  | none => G.fee x y Z i * realMass i D hj x y (outputWord A i Z)
  | some Y => largeMass i D Y x y (integerWord A (A.deck i) Z)

include call in
lemma shape_cap (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (Z : Table I.n j) (i) :
    |G.shape D hj x Z i| ≤ exp (b^8) := by
  rw [shape]
  split
  · exact continuous_cap call i hb hE h hi _
  next Y he => exact large_cap call i hb hE h hi (G.size _ _ he) _

include call in
lemma shape_lip (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hr : 0 ≤ r) (hm : Move A Z Z' r) (i) :
    |G.shape D hj x Z i - G.shape D hj x Z' i| ≤ exp (b^12)*r := by
  have hu (k) : |outputWord A i Z k - outputWord A i Z' k| ≤ exp (b^11)*r :=
    (real_word_lip hj (A.norm i) hr hm k).trans (mul_le_mul_of_nonneg_right (word_cost A.big hb) hr)
  apply le_trans (b:=exp (b^8)*(exp (b^11)*r))
  · rw [shape,shape]
    split
    · exact continuous_lip call i hb hE h hi (by positivity) hu
    next Y he => exact large_lip call i hb hE h hi (G.size _ _ he) (by positivity) hu
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_cost (A.big.trans hb) (by decide) (by decide)) hr

include call in
lemma model_cap (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (Z : Table I.n j) (i) :
    |G.model D hj x y Z i| ≤ exp (b^9) := by
  rw [model,abs_mul]
  exact (mul_le_mul (G.fee_cap hb h y Z i) (G.shape_cap call hb hE h hi Z i)
    (abs_nonneg _) (exp_pos _).le).trans (two_cost (A.big.trans hb) (by decide) (by decide))

include call in
lemma model_lip (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (he : Match A (modulus x) Z Z')
    (hr : 0 ≤ r) (hm : Move A Z Z' r) (i) :
    |G.model D hj x y Z i - G.model D hj x y Z' i| ≤ exp (b^13)*r := by
  rw [model,model,← G.matched h he y i,← mul_sub,abs_mul]
  apply (mul_le_mul (G.fee_cap hb h y Z i) (G.shape_lip call hb hE h hi hr hm i)
    (abs_nonneg _) (exp_pos _).le).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (two_cost (A.big.trans hb) (by decide) (by decide)) hr

end Kinds
end LiftLaw
end DN
end FourTerm
