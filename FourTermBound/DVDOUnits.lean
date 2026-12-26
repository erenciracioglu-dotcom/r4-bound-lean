module

public import FourTermBound.DVSampledFiber
public import FourTermBound.DVDNRange
public import FourTermBound.DVDOAssignments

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

def radius : Var A.total → ℝ
  | none => 1
  | some r => if r.val < I.n+32 then 1 else sigma p

def mesh (i : Fin I.n) (r : Var A.total) := A.radius r / A.pitch i r

lemma radius_pos (r : Var A.total) : 0 < A.radius r := by
  cases r <;> simp only [radius]
  · exact one_pos
  split
  · exact one_pos
  exact exp_pos _

lemma mesh_pos (i : Fin I.n) (r : Var A.total) : 0 < A.mesh i r :=
  div_pos (A.radius_pos r) (A.pitch_pos i r)

lemma mesh_root (i : Fin I.n) : A.mesh i none = I.H i := by
  simp [mesh,radius,pitch]

lemma mesh_extra (i : Fin I.n) (k : Fin 32) :
    A.mesh i (some (A.extra k)) = (I.H i:ℝ)/T p := by
  simp [mesh,radius,pitch,A.extra_idx,show I.n+k.val < I.n+32 by omega,A.extra_side]

lemma half_radius (h : Bool) (r : Var A.total) : A.half h r ≤ A.radius r := by
  have ht : 0 < tau (B p) := exp_pos _
  have hn : 1 ≤ (A.total:ℝ) := by exact_mod_cast A.total_pos
  have hz := tau_small A.big
  cases r with
  | none =>
    cases h <;> simp only [half,radius,ite_true,Bool.false_eq_true,ite_false] <;>
      linarith only [ht,hz]
  | some r =>
    rw [half,noiseWidth,radius]
    split
    · rw [jitter,div_le_iff₀ (by positivity)]
      linarith only [hz,Nat.cast_nonneg (α:=ℝ) I.n]
    exact div_le_self (exp_pos _).le (by linarith only [hn])

lemma mesh_large (call : Call p C δ w t I f U) (i : Fin I.n) (r : Var A.total) :
    exp (P p^12) ≤ A.mesh i r :=
  (raw_size call i).trans ((A.scale_min call true i r).trans
    (div_le_div_of_nonneg_right (A.half_radius true r) (A.pitch_pos i r).le))

lemma choice_mem (h : Bool) (i : Fin I.n) (r : Var A.total) (n : ℤ) :
    n ∈ A.choices h i r ↔ |A.pitch i r*(n:ℝ)-A.location h i r| ≤ A.half h r :=
  mem_lattice (A.pitch_pos i r) n

end Chart
end DN
end FourTerm
