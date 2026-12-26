module

public import FourTermBound.DVSeriesGroups
public import FourTermBound.DVSheetSeries
public import FourTermBound.DVDOLattices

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

open Cubes Cubes.Count
variable {j q : ℕ} {V : Progressions A.total} {s : ℝ}

namespace LiftLaw
variable (call : Call p C δ w t I f U)

abbrev Axis (A : Chart p w U) := Fin A.large.a ⊕ Fin A.small.a
abbrev Vectors (A : Chart p w U) (j : ℕ) := Series.Words (Axis A) j

def factors (A : Chart p w U) (V : Progressions A.total) (m : Assign A j q) (b : ℝ) :
    Series.Bundle (Axis A) j :=
  Series.joinedFamily A.large.R A.small.R (actual (A:=A) V)
    (DJ.squares A.large.N) (DJ.squares A.small.N) m (b^6)

def outputAtoms (A : Chart p w U) (z : Vectors A j) (Y : ActualTable A j) :=
  Series.joinedOutputs A.large.R A.small.R (DJ.squares A.large.N)
    (DJ.squares A.small.N) z Y

def outputAvg (A : Chart p w U) (V : Progressions A.total)
    (m : Assign A j q) (z : Vectors A j) :=
  cavg (cubes j (actual (A:=A) V)) fun Y =>
    if Series.congruent q Y = m then outputAtoms A z Y else 0

theorem factor_avg (m : Assign A j q) (z : Vectors A j) (b : ℝ) :
    outputAvg A V m z = (factors A V m b).original z :=
  Series.joined_assignment A.large.R A.small.R (actual (A:=A) V)
    (DJ.squares A.large.N) (DJ.squares A.small.N) m z (b^6)

include call in
theorem factor_price (hj : j ≤ 3) (hv : DI.Slice b A.box V)
    (hb : B p ≤ b) (m : Assign A j q) : (factors A V m b).Priced b := by
  have hl := A.big.trans hb
  have hb' : 1 ≤ b := by linarith
  have hs : b ≤ b^6 := le_self_pow₀ hb' (by decide)
  have hr : (b^6)^4 ≤ b^30 := by rw [← pow_mul]; exact pow_le_pow_right₀ hb' (by decide)
  refine ⟨hl,?_,hj,?_⟩
  · rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    exact (Nat.cast_le.mpr A.count).trans (call.capacity.trans hb)
  unfold factors Series.joinedFamily
  apply Series.Bundle.join_sound
  · apply Series.family_sound _ _ _ _ _ hr
    exact fun i => ⟨_,A.large.valid (fun k => Fin.natAdd A.longs (Fin.castAdd A.small.n k))
      A.sides_large hj hv hb hs i⟩
  apply Series.family_sound _ _ _ _ _ hr
  exact fun i => ⟨_,A.small.valid (fun k => Fin.natAdd A.longs (Fin.natAdd A.large.n k))
    A.sides_small hj hv hb hs i⟩

end LiftLaw
end DN
end FourTerm
