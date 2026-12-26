module

public import FourTermBound.DVChannelWeight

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


variable (r : Fin A.a)

variable {Y : ℝ}

variable {u u' : Pos j → ℝ} {l' : ℝ}

attribute [local irreducible] thresholdLarge wideCase

lemma large_index (h : passes D hj b x) (Y : ℝ) (y : ActualTable A j) :
    0 < (largeImage Y x y).index ∧ ((largeImage Y x y).index:ℝ) ≤ exp (14*b^4) := by
  rw [largeImage]
  split
  · exact (index_cost h y).2.2
  exact long_index h

lemma large_pattern (h : passes D hj b x) (Y : ℝ) {y' : ActualTable A j}
    (he : pattern x y = pattern x y') : largeImage Y x y = largeImage Y x y' := by
  simp only [largeImage,(pattern_lattices h he).2]

lemma large_covers (h : passes D hj b x) (Y : ℝ) (y : ActualTable A j) :
    Covers (largeImage Y x y) (modulus x) := by
  rw [largeImage]
  split
  · exact (covers h y).2
  exact long_cover h

include call in
theorem real_formula (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (u : Pos j → ℝ) :
    |realMass r D hj x y u - realMass r D hj x 0 u| ≤ exp (-(b^90)) :=
  (all_valid call r hb hE h hi).real_change (blank_fits r hi) (same_chosen D r x y 0) u

include call in
lemma continuous_cap (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (u : Pos j → ℝ) :
    |realMass r D hj x 0 u| ≤ exp (b^8) :=
  (all_valid call r hb hE h hi).real_cap (same_chosen D r x y 0) u

include call in
lemma continuous_lip (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hr : 0 ≤ l') (hu : ∀ i, |u i-u' i| ≤ l') :
    |realMass r D hj x 0 u - realMass r D hj x 0 u'| ≤ exp (b^8)*l' :=
  (all_valid call r hb hE h hi).real_lip (same_chosen D r x y 0) hr hu

end LiftLaw
end DN
end FourTerm
