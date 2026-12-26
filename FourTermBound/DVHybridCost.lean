module

public import FourTermBound.DVHybrid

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

open MeasureTheory CX
variable {q : ℕ}

open DS

namespace Segment
variable (J : Segment A b) (R : Drawn A)

variable {L : ℝ} {F : Vec A.longs → Pt A.longs → ℝ}

lemma long_rounding {p q : ℕ} (h : 100 ≤ E p) (hb : b ≤ E p) (hq : (q:ℝ) ≤ exp (E p)) :
    rounding p b q ≤ exp (-(5*E p)) := by
  have ht : exp (E p^3) ≤ T p := by rw [T]; exact Nat.le_ceil _
  have h₁ : 2 ≤ exp (E p) := by linarith only [h,add_one_le_exp (E p)]
  have h₂ := power_step h (by decide : 1 < 3)
  rw [pow_one] at h₂
  rw [rounding,div_le_iff₀ (time_pos p)]
  apply (mul_le_mul (mul_le_mul h₁ hq (Nat.cast_nonneg q) (exp_pos _).le)
    (exp_monotone hb) (exp_pos _).le (by positivity)).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left ht (exp_pos _).le)
  rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [h,h₂]

lemma mesh_bound (hb : b ≤ E p) (hq : (q:ℝ) ≤ exp (E p)) :
    J.mesh q ≤ exp (-(5*E p)) := by
  have he := (A.big.trans J.room).trans hb
  apply le_trans _ (long_rounding he hb hq)
  unfold mesh rounding
  rw [mul_assoc,mul_comm (J.V.step:ℝ),← mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left J.fits.step (by positivity))
    (time_pos p).le

theorem hybrid_cost (call : Call p C δ w t I f U) (hb : b ≤ E p)
    (hq : 0 < q) (he : (q:ℝ) ≤ exp (E p)) (hd : q ∣ cover p w)
    (hf : Hybrid q L F) (hl : L ≤ exp (E p)) :
    |(avg J.indices.support fun r => F (atTime p r) r) - J.ideal R F| ≤ sigma p := by
  have hh := (A.big.trans J.room).trans hb
  have ht := J.mesh_bound hb he
  have hn : (A.longs:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (Nat.le_add_right _ A.actual)).trans (A.parameters.dim call)
  have hn' : (A.longs:ℝ) ≤ exp (E p) :=
    (hn.trans (J.room.trans hb)).trans (by linarith only [add_one_le_exp (E p)])
  apply (J.hybrid R hq hd hf (ht.trans (exp_le_one_iff.mpr (by linarith only [hh])))).trans
  have hr : 0 ≤ rounding p b q := div_nonneg (by positivity) (time_pos _).le
  have hm : 0 ≤ J.mesh q := div_nonneg (by positivity) (time_pos _).le
  apply (add_le_add (mul_le_mul hn' (long_rounding hh hb he) hr (exp_pos _).le)
    (mul_le_mul hl ht hm (exp_pos _).le)).trans
  rw [← two_mul,← exp_add,sigma]
  have h₁ : 2 ≤ exp (E p) := by linarith only [hh,add_one_le_exp (E p)]
  apply (mul_le_mul_of_nonneg_right h₁ (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [hh]

end Segment
end DN
end FourTerm
