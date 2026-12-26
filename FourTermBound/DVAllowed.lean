module

public import FourTermBound.DVInputBounds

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

def sideAt (A : Chart p w U) : Var A.total → ℝ
  | none => 1
  | some i => A.sides i

def Allowed (A : Chart p w U) (u : Mono A.total → ℤ) :=
  ∀ s t : Var A.total, |(u (mon s t):ℝ)| ≤ sideAt A s * sideAt A t

lemma site_allowed {z : Pt A.total} (hz : z ∈ A.box.sites) :
    Allowed A (atMono (A.homogeneous z)) := by
  have hv (i) : |(A.homogeneous z i:ℝ)| ≤ sideAt A i := by
    cases i with
    | none => simp [Chart.homogeneous,sideAt]
    | some i =>
      obtain ⟨hl,hh⟩ := (A.box.mem z).mp hz i
      rw [Chart.homogeneous,sideAt,abs_of_nonneg (by exact_mod_cast hl : (0:ℝ) ≤ z i)]
      exact_mod_cast hh.le
  intro s t
  rw [at_mon,Int.cast_mul,abs_mul]
  exact mul_le_mul (hv _) (hv _) (abs_nonneg _) ((abs_nonneg _).trans (hv _))

lemma single_allowed (A : Chart p w U) (m : Mono A.total) : Allowed A (unitAt m) := by
  have hv (i) : 1 ≤ sideAt A i := by
    cases i with
    | none => exact le_rfl
    | some i => rw [sideAt]; exact_mod_cast A.side_pos i
  intro s t
  apply le_trans _ (one_le_mul_of_one_le_of_one_le (hv s) (hv t))
  unfold unitAt
  split <;> simp

variable {u : Mono A.total → ℤ} (hu : Allowed A u)
include hu

lemma all_allowed (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (m : Mono A.total) :
    |(u m:ℝ)| ≤ (allRow (A:=A) D i).length m := by
  have h := hu m.val.1 m.val.2
  rw [mon_restore] at h
  have he (s) : sideAt A s = (allRow (A:=A) D i).extent s := by cases s <;> rfl
  rw [he,he] at h
  exact h

lemma pure_allowed (D : Products p A.a (DS.rest p A.a)) (i : Fin A.a) (m : Mono A.longs) :
    |(u (renamed (keepLong A) m):ℝ)| ≤ (pureRow (A:=A) D i).length m := by
  have h := hu (m.val.1.map (keepLong A)) (m.val.2.map (keepLong A))
  have he (s : Var A.longs) :
      sideAt A (s.map (keepLong A)) = (pureRow (A:=A) D i).extent s := by
    cases s with
    | none => rfl
    | some k =>
      change (A.sides (Fin.castAdd A.actual k):ℝ) = T p
      rw [A.sides_long]
  rw [he,he] at h
  exact h

end LiftLaw
end DN
end FourTerm
