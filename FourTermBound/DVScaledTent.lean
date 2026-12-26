module

public import FourTermBound.DVPairScale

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

variable {z z' : Pos j → ℝ} {r : ℝ}


variable (call : Call p C δ w t I f U) {x y : ℝ}

def Short := ∀ i, (R.side i:ℝ) ≤ exp (1000*P p)

include call

lemma unit_rate (h : R.Short) (hy : 0 < Y) (m : Mono n) :
    Y / R.unit Y m ≤ exp (2001*P p) := by
  have hh (k) : R.extent k ≤ exp (1000*P p) := by
    cases k with
    | none => exact one_le_exp (by linarith only [call.high_P])
    | some i => exact h i
  have hl : R.length m ≤ exp (2000*P p) := by
    apply (mul_le_mul (hh m.val.1) (hh m.val.2) (R.extent_pos _).le (exp_pos _).le).trans
    rw [← exp_add]
    exact exp_monotone (by linarith only)
  have hv : exp (-P p) ≤ R.amount m :=
    (exp_le_exp.mpr (neg_le_neg (LiftLaw.base_time call))).trans
      (R.amount_bound call.forecast.large m).1
  have hd := R.length_pos m
  have ha := R.amount_pos m
  rw [show Y / R.unit Y m = R.length m / R.amount m by unfold unit; field_simp,
    div_le_iff₀ ha]
  apply hl.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
  rw [← exp_add,exp_le_exp]
  linarith only

lemma scalar_pair (h : R.Short) (hy : 0 < Y) (m : Mono n) (hr : 0 ≤ r)
    (g : ℝ → ℝ) (hc : ∀ x, |g x| ≤ exp (2*B p^6+3))
    (hl : ∀ x y, |g x-g y| ≤ exp (2*B p^6+3)*|x-y|)
    (hm : |x-y| ≤ Y*(exp (10*P p)*r)) :
    PairBound (P p^2) r (Y / R.unit Y m * g (x/R.unit Y m))
      (Y / R.unit Y m * g (y/R.unit Y m)) :=
  (PairBound.rescale hr hy (div_pos (mul_pos hy (R.amount_pos _)) (R.length_pos _))
    (by linarith only [call.high_P]) (by linarith only [call.high_P])
    (R.unit_rate call h hy m) hc hl hm).increase hr (scalar_budget call)

lemma real_pair (h : R.Short) (m : Mono n) (hr : 0 ≤ r)
    (hm : |x-y| ≤ exp (10*P p)*r) :
    PairBound (P p^2) r (Stretch.adjust (R.unit 1) R.realBump m x)
      (Stretch.adjust (R.unit 1) R.realBump m y) := by
  have hh := R.shape call.forecast.large le_rfl id
  have ht := R.scalar_pair call h one_pos m hr (R.realBump m) (hh.cap m) (hh.lip m)
    (by rwa [one_mul] : |x-y| ≤ 1*(exp (10*P p)*r))
  simpa only [Stretch.adjust,div_eq_mul_inv,one_mul,mul_comm] using ht

lemma integer_pair (h : R.Short) (hy : 0 < Y) (hw : R.Wide Y) (m : Mono n) (hr : 0 ≤ r)
    {k l : ℤ} (hm : |(k:ℝ)-l| ≤ Y*(exp (10*P p)*r)) :
    PairBound (P p^2) r (Y * R.atoms Y m k) (Y * R.atoms Y m l) := by
  have ht := R.all_samples call.forecast.large (LiftLaw.base_time call) hw m
  have he := R.scalar_pair call h hy m hr _ ht.cap ht.lip hm
  rw [ht.val,ht.val,← mul_assoc,← mul_assoc,div_mul_cancel₀ _ ht.pos.ne'] at he
  exact he

end CoeffRow
end DN
end FourTerm
