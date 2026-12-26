module

public import FourTermBound.DVChannelPair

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

lemma all_wide (hy : (T p:ℝ)^10000 ≤ Y) : (allRow (A:=A) D r).Wide Y := by
  refine ⟨1000,by norm_num,?_,?_⟩
  · intro i
    apply (A.upper_side i).trans
    rw [← time_eq,← exp_nat_mul]
    norm_num
  apply le_trans _ hy
  rw [← time_eq,← exp_nat_mul,exp_le_exp]
  have hp : 0 ≤ P p := by
    rw [P]
    exact log_nonneg ((one_le_exp (by linarith only [A.big] : 0 ≤ 3*B p)).trans
      (Chart.long_min A.big))
  norm_num
  linarith only [hp]

lemma pure_wide (hy : (T p:ℝ)^1000 ≤ Y) : (pureRow (A:=A) D r).Wide Y := by
  refine ⟨1,zero_le_one,?_,?_⟩
  · intro i
    rw [one_mul,time_eq]
    exact le_rfl
  apply le_trans _ hy
  rw [← time_eq,← exp_nat_mul,exp_le_exp]
  have hp : 0 ≤ P p := by
    rw [P]
    exact log_nonneg ((one_le_exp (by linarith only [A.big] : 0 ≤ 3*B p)).trans
      (Chart.long_min A.big))
  norm_num
  linarith only [hp]

lemma all_fits (hi : In (rows (combine x y)) A.box.sites) :
    (allRow (A:=A) D r).Fits (combine x y) := A.vertex_size hi

lemma pure_fits (hi : In (rows (combine x y)) A.box.sites) :
    (pureRow (A:=A) D r).Fits x := by
  intro i u
  have hh := A.vertex_size hi (Fin.castAdd A.actual i) u
  rw [combine,Fin.append_left,A.sides_long] at hh
  exact hh

lemma blank_fits (hi : In (rows (combine x y)) A.box.sites) :
    (allRow (A:=A) D r).Fits (combine x 0) := by
  intro i u
  change _ ≤ (A.sides i:ℝ)
  unfold Chart.total at i
  cases i using Fin.addCases with
  | left i =>
    have hh := A.vertex_size hi (Fin.castAdd A.actual i) u
    simpa only [combine,Fin.append_left] using hh
  | right i => simp [combine,Fin.append_right]

include call in
lemma base_time : E p ≤ P p :=
  (le_self_pow₀ (by linarith only [dm_long call.forecast.large]) (by decide : (2:ℕ) ≠ 0)).trans
    call.late.size.1

include call in
theorem all_valid (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) :
    (allRow (A:=A) D r).Valid (A.pairedAt D hj r) (combine x y) b :=
  ⟨A.big,hb,hE,base_time call,(A.parameters.dim call).trans hb,hj,all_fits r hi,
    pair_here D r hj,A.pairedAt_inj D hj r,((good_iff hj D b x y).mpr h).2.2.2 r⟩

include call in
theorem pure_valid (hb : B p ≤ b) (hE : b^100 ≤ E p) (h : passes D hj b x)
    (hi : In (rows (combine x y)) A.box.sites) :
    (pureRow (A:=A) D r).Valid (longPair (A:=A) D r hj) x b := by
  refine ⟨A.big,hb,hE,base_time call,?_,hj,pure_fits r hi,pure_here D r hj,
    long_inj D r hj,?_⟩
  · exact (Nat.cast_le.mpr (show A.longs ≤ A.total by unfold Chart.total;omega)).trans
      ((A.parameters.dim call).trans hb)
  rw [pure_matrix D r x 0 hj]
  exact h.2.2.2 r

end LiftLaw
end DN
end FourTerm
