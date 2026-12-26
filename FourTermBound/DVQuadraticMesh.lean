module

public import FourTermBound.DVQuadraticValid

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

open Matrix Cubes Cubes.Count FiberSum FiberSum.Split FiberSum.LinearMesh DM
variable {j : ℕ} {Y : ℝ}

namespace CoeffRow
variable (R : CoeffRow p n) {X X' : Table n j} {e : Moving j × Bool → Fin n}

def Wide (Y : ℝ) :=
  ∃ u : ℝ, 0 ≤ u ∧ (∀ i, (R.side i:ℝ) ≤ exp (u*P p)) ∧ exp ((990+2*u)*P p) ≤ Y

lemma width (hB : 100 ≤ B p) (hP : E p ≤ P p) (hw : R.Wide Y) (m : Mono n) :
    exp (900*P p) ≤ R.unit Y m := by
  obtain ⟨u,hu,hi,hy⟩ := hw
  have hp : 100 ≤ P p := hB.trans ((E_size hB).1.trans hP)
  have hm (s) : R.extent s ≤ exp (u*P p) := by
    cases s with
    | none => exact one_le_exp (mul_nonneg hu (by linarith only [hp]))
    | some i => exact hi i
  have hs : R.length m ≤ exp (u*P p) * exp (u*P p) :=
    mul_le_mul (hm _) (hm _) (R.extent_pos _).le (exp_pos _).le
  rw [unit,le_div_iff₀ (R.length_pos m)]
  apply (mul_le_mul_of_nonneg_left hs (exp_pos _).le).trans
  apply le_trans _ (mul_le_mul hy (R.amount_bound hB m).1 (exp_pos _).le
    ((exp_pos _).trans_le hy).le)
  rw [sigma,← exp_add,← exp_add,← exp_add,exp_le_exp]
  linarith only [hp,hP]

namespace Valid
variable {R} (h : R.Valid e X b)
include h

lemma inputs (hw : R.Wide Y) (m : Mono n) :
    Sample (R.unit Y m) (2*b^6+3) (R.atoms Y m) := by
  apply R.sample h.high h.size _ m
  intro k
  apply le_trans _ (R.width h.high h.scale hw k)
  apply (mul_le_mul_of_nonneg_right
    (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [h.large,h.late,h.scale,pow_le_pow_right₀
    (by linarith only [h.big] : 1 ≤ b) (by decide : 6 ≤ 100)]

lemma mesh (hw : R.Wide Y) (m : Mono n) :
    ((left (slot h.inj) (quadratics X)).det.natAbs:ℝ) ≤ 6*sigma p*R.unit Y m := by
  apply h.raw_det.trans
  apply le_trans _ (mul_le_mul (by unfold sigma; linarith only [exp_pos (-E p)] : sigma p ≤ 6*sigma p)
    (R.width h.high h.scale hw m) (exp_pos _).le (mul_nonneg (by norm_num) (exp_pos _).le))
  rw [sigma,← exp_add,exp_le_exp]
  linarith only [h.scale,h.large]

theorem ready (hw : R.Wide Y) :
    Split.Ready (slot h.inj) (quadratics X) (R.unit Y) (R.atoms Y) Y (2*b^6+3) (6*sigma p) := by
  have hy : 0 < Y := by
    obtain ⟨_,_,_,hh⟩ := hw
    exact (exp_pos _).trans_le hh
  refine ⟨hy,h.inputs hw,h.minor hy,?_,mul_nonneg (by norm_num) (exp_pos _).le,
    h.small,fun i => h.mesh hw (incl _ i)⟩
  intro i k
  apply (R.scaled_entry h.fits hy i (incl (slot h.inj) k)).trans
  linarith only [(R.amount_bound h.high (incl (slot h.inj) k)).2,
    add_one_le_exp (2*b^6+3),show 0 ≤ b^6 by positivity]

end Valid
end CoeffRow
end DN
end FourTerm
