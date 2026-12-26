module

public import FourTermBound.DVDOUnits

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

namespace Chart
variable (A : Chart p w U)

open Cubes Cubes.Count FiberSum.LinearMesh
variable {j : ℕ}

lemma room (h : Bool) (i : Fin I.n) (r : Var A.total) :
    A.half h r + |A.location h i r| ≤ A.radius r := by
  have ht : 0 < tau (B p) := exp_pos _
  have hz := tau_small A.big
  cases h
  · cases r <;> simpa [location] using A.half_radius false _
  cases r with
  | none =>
    simp only [half,radius,location,ite_true,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    linarith only [ht]
  | some r =>
    by_cases he : r.val = i.val
    · simp only [half,radius,location,noiseWidth,he,ite_true]
      rw [abs_of_pos (by positivity)]
      have hu : jitter (tau (B p)) I.n ≤ tau (B p) :=
        div_le_self ht.le (by linarith only [Nat.cast_nonneg (α:=ℝ) I.n])
      simp only [show i.val < I.n+32 by omega,ite_true]
      linarith only [hu,hz]
    simpa [location,he] using A.half_radius true (some r)

lemma within (h : Bool) (i : Fin I.n) (r : Var A.total) (k : ℤ)
    (hk : k ∈ A.choices h i r) : |(k:ℝ)| ≤ A.mesh i r := by
  rw [mesh,le_div_iff₀ (A.pitch_pos i r),mul_comm,← abs_of_pos (A.pitch_pos i r),← abs_mul]
  have hx := (A.choice_mem h i r k).mp hk
  simpa only [sub_zero] using (abs_sub_le (A.pitch i r*(k:ℝ)) (A.location h i r) 0 |>.trans
    (by simpa using (add_le_add_left hx |A.location h i r|).trans (A.room h i r))) 

lemma sum_within (i : Fin I.n) (r : Var A.total)
    (k : ℤ) (hk : k ∈ A.choices true i r) (l : ℤ) (hl : l ∈ A.choices false i r) :
    |((k+l:ℤ):ℝ)| ≤ 2*A.mesh i r := by
  rw [Int.cast_add,two_mul]
  exact (abs_add_le _ _).trans (add_le_add (A.within true i r k hk) (A.within false i r l hl))

end Chart
end DN
end FourTerm
