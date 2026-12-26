module

public import FourTermBound.DVChannelSize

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

def thresholdLarge (p : ℕ) := (T p:ℝ)^10000
lemma enough_wide (h : thresholdLarge p ≤ Y) : (allRow (A:=A) D r).Wide Y :=
  all_wide r (by rw [thresholdLarge] at h; exact h)
attribute [local irreducible] thresholdLarge
def wideCase (p : ℕ) (Y : ℝ) := thresholdLarge p < Y
lemma wideCase.le (h : wideCase p Y) : thresholdLarge p ≤ Y :=
  le_of_lt (a:=thresholdLarge p) (b:=Y) h
attribute [local irreducible] wideCase

def largeImage (Y : ℝ) (x : LongTable A j) (y : ActualTable A j) :=
  if wideCase p Y then (square (rows (combine x y))).range else (square (rows x)).range

def largeMass (D : Products p A.a (DS.rest p A.a)) (Y : ℝ)
    (x : LongTable A j) (y : ActualTable A j) (z : Pos j → ℤ) :=
  if wideCase p Y then (allRow D r).discrete Y (combine x y) z
    else (pureRow D r).discrete Y x z

def largeShape (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (Y : ℝ) (x : LongTable A j) :=
  if wideCase p Y then
    (allRow D r).smooth (A.pairedAt_inj D hj r) Y (combine x 0)
  else (pureRow D r).smooth (long_inj D r hj) Y x

def realMass (D : Products p A.a (DS.rest p A.a)) (hj : j ≤ 3)
    (x : LongTable A j) (y : ActualTable A j) :=
  (allRow D r).realLaw (A.pairedAt_inj D hj r) (combine x y)

include call in
theorem large_formula (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hy : (T p:ℝ)^1000 ≤ Y) (z : Pos j → ℤ) :
    ∃ ε : ℝ, |ε| ≤ exp (-(b^90)) ∧
    largeMass r D Y x y z =
      if z ∈ largeImage Y x y then
        (largeImage Y x y).index * (largeShape r D hj Y x (FiberSum.target Y z)+ε)
      else 0 := by
  by_cases hh : wideCase p Y
  · simp only [largeMass,largeImage,largeShape,hh,ite_true]
    exact (all_valid call r hb hE h hi).integer (enough_wide r hh.le) (blank_fits r hi)
      (same_chosen D r x y 0) z
  simp only [largeMass,largeImage,largeShape,hh,ite_false]
  exact (pure_valid call r hb hE h hi).integer (pure_wide r hy) (pure_fits r hi)
    (fun _ _ => rfl) z

include call in
lemma large_cap (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hy : (T p:ℝ)^1000 ≤ Y) (u : Pos j → ℝ) :
    |largeShape r D hj Y x u| ≤ exp (b^8) := by
  unfold largeShape
  split
  · rename_i hh
    exact (all_valid call r hb hE h hi).smooth_cap (enough_wide r hh.le) (same_chosen D r x y 0) u
  exact (pure_valid call r hb hE h hi).smooth_cap (pure_wide r hy) (fun _ _ => rfl) u

include call in
lemma large_lip (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) (hy : (T p:ℝ)^1000 ≤ Y)
    (hr : 0 ≤ l') (hu : ∀ i, |u i-u' i| ≤ l') :
    |largeShape r D hj Y x u - largeShape r D hj Y x u'| ≤ exp (b^8)*l' := by
  unfold largeShape
  split
  · rename_i hh
    exact (all_valid call r hb hE h hi).smooth_lip (enough_wide r hh.le) (same_chosen D r x y 0) hr hu
  exact (pure_valid call r hb hE h hi).smooth_lip (pure_wide r hy) (fun _ _ => rfl) hr hu

end LiftLaw
end DN
end FourTerm
