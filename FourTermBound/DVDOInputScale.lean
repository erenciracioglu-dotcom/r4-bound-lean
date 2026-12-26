module

public import FourTermBound.DVDOWidth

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

lemma radius_cost (hb : 100 ≤ b) {s x : ℝ} (hs : 0 < s) (hx : 0 < x) (hx' : x ≤ b+32) :
    s ≤ exp (b^11)*(s*exp (-(b^10))/(1000*x)) := by
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),mul_left_comm (exp _),← exp_add]
  apply mul_le_mul_of_nonneg_left _ hs.le
  have hc : 1000*x ≤ exp 1000*exp (b+32) :=
    mul_le_mul (by linarith only [add_one_le_exp 1000])
      (by linarith only [hx',add_one_le_exp (b+32)]) hx.le (exp_pos _).le
  apply hc.trans
  rw [← exp_add,exp_le_exp]
  have he := power_step hb (by decide : 1 < 10)
  rw [pow_one] at he
  linarith only [he,hb,power_step hb (by decide : 10 < 11)]

lemma radius_half (call : Call p C δ w t I f U) (hb : B p ≤ b) (h : Bool) (r : Var A.total) :
    A.radius r ≤ exp (b^11)*A.half h r := by
  have hl := A.big.trans hb
  have ht : exp (-(b^10)) ≤ tau (B p) :=
    exp_monotone (neg_le_neg (pow_le_pow_left₀ (by linarith only [A.big]) hb _))
  have hw : 1 ≤ exp (b^11)*tau (B p) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
    rw [← exp_add]
    apply one_le_exp
    linarith only [power_step hl (by decide : 10 < 11),pow_nonneg (by linarith only [hl] : 0 ≤ b) 10]
  cases r with
  | none =>
    rw [radius,half]
    apply hw.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    split
    · linarith only [tau_small A.big]
    exact le_rfl
  | some r =>
    rw [radius,half,noiseWidth]
    split
    · apply (radius_cost hl one_pos (x:=I.n+32) (by positivity)
        (add_le_add (call.dimension.trans hb) le_rfl)).trans
      rw [one_mul]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity)) (exp_pos _).le
    have hm : (A.total:ℝ) ≤ b := (A.parameters.dim call).trans hb
    have hp : 0 < (A.total:ℝ) := by exact_mod_cast A.total_pos
    apply (radius_cost hl (show 0 < sigma p from exp_pos _) hp (by linarith only [hm])).trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have hz : 0 < sigma p := exp_pos _
    apply le_trans (b:=sigma p/(1000*A.total)) _
      (div_le_div_of_nonneg_left hz.le (by positivity) (by linarith only [hp]))
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_of_le_one_right hz.le (exp_le_one_iff.mpr (neg_nonpos.mpr
      (pow_nonneg (by linarith only [hl]) _)))

lemma mesh_count (call : Call p C δ w t I f U) (hb : B p ≤ b)
    (h : Bool) (i : Fin I.n) (r : Var A.total) :
    A.mesh i r ≤ exp (b^11)*(A.choices h i r).card := by
  have he : 1 ≤ A.half h r / A.pitch i r :=
    ((one_le_exp (by positivity)).trans (raw_size call i)).trans (A.scale_min call h i r)
  apply le_trans _ (mul_le_mul_of_nonneg_left (lattice_lower he le_rfl) (exp_pos _).le)
  rw [mesh,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (A.radius_half call hb h r) (A.pitch_pos _ _).le

def rowWeights (i : Fin I.n) (r : Var A.total) := Trap.law (A.choices true i r) (A.choices false i r)

lemma row_samples (call : Call p C δ w t I f U) (hb : B p ≤ b)
    (i : Fin I.n) (r : Var A.total) :
    Sample (A.mesh i r) (2*b^11) (A.rowWeights i r) :=
  Trap.sample ((one_le_exp (by positivity)).trans (A.mesh_large call i r))
    (pow_nonneg (by linarith only [hb,A.big]) _)
    (A.mesh_count call hb true i r) (A.mesh_count call hb false i r) (A.sum_within i r)

end Chart
end DN
end FourTerm
