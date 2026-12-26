module

public import FourTermBound.DVAxisCost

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



open CoeffRow

open DM
attribute [local irreducible] thresholdLarge wideCase

variable {u : Word A.total} {Y : ℝ} {z : Word A.total}

include call in
lemma big_sum (i : Fin A.a) (hy : 0 < Y)
    (hp : z ∈ bigPool (A:=A) D i Y) (hw : bigWeight (A:=A) D i Y z ≠ 0) (hu : Allowed A u) :
    |((∑ m, u m * z m : ℤ):ℝ)| ≤ Y * axisCost p := by
  rw [bigPool] at hp
  rw [bigWeight] at hw
  split at hp
  next h =>
    rw [ite_eq_left h] at hw
    exact int_sum _ A.big (A.parameters.dim call) hy hw u (all_allowed hu D i)
  next h =>
    rw [ite_eq_right h] at hw
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    rw [show extendWord (keepLong A) v ∘ renamed (keepLong A) = v from
      funext (extend_read (keep_inj A) v)] at hw
    rw [read_extended]
    have hn : (A.longs:ℝ) ≤ B p :=
      (Nat.cast_le.mpr (Nat.le_add_right _ A.actual)).trans (A.parameters.dim call)
    exact int_sum _ A.big hn hy hw (u ∘ renamed (keepLong A)) (pure_allowed hu D i)

namespace Lottery
variable {β : Type} [Fintype β] (L : Lottery A β) {s : Tickets A β}

lemma nonzero (hs : L.weight D s ≠ 0) (i : β) :
    s i ∈ bigPool (A:=A) D (L.loc i) (L.size i) ∧
      bigWeight (A:=A) D (L.loc i) (L.size i) (s i) ≠ 0 := by
  rw [weight,Whole.independent] at hs
  split at hs
  next hh =>
    refine ⟨Fintype.mem_piFinset.mp hh i,fun he => hs ?_⟩
    rw [prod_eq_zero (mem_univ i) he,ENNReal.ofReal_zero]
  contradiction

omit [Fintype β] in
lemma size_pos (i) : 0 < L.size i := (pow_pos (time_pos _) _).trans_le (L.lower i)

include call in
lemma big_cost (hs : L.weight D s ≠ 0) (hu : Allowed A u) (i : β) :
    |((∑ m, u m * s i m : ℤ):ℝ)| ≤ L.size i * axisCost p :=
  big_sum call (L.loc i) (L.size_pos i) (L.nonzero hs i).1 (L.nonzero hs i).2 hu

end Lottery
end LiftLaw
end DN
end FourTerm
