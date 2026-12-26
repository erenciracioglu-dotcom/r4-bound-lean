module

public import FourTermBound.DVQuadraticUnits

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

structure Valid (e : Moving j × Bool → Fin n) (X : Table n j) (b : ℝ) : Prop where
  high : 100 ≤ B p
  size : B p ≤ b
  late : b^100 ≤ E p
  scale : E p ≤ P p
  dim : (n:ℝ) ≤ b
  degree : j ≤ 3
  fits : R.Fits X
  chosen : R.Chosen e
  inj : Function.Injective e
  det : exp (-(b^4)) ≤ |(Cubes.Count.scaled e X (T p)).det|

namespace Valid
variable {R} (h : R.Valid e X b)
include h

lemma big : 100 ≤ b := h.high.trans h.size
lemma large : 100 ≤ P p := h.high.trans ((E_size h.high).1.trans h.scale)

lemma count : Fintype.card (Pos j) ≤ 7 := by
  have hj := h.degree
  interval_cases j <;> decide

lemma minor (hY : 0 < Y) :
    Minor (Split.core (slot h.inj) (quadratics X) (R.unit Y) Y) (2*b^6+3) := by
  have hp : 1 ≤ b := by linarith only [h.big]
  refine ⟨by linarith only [one_le_pow₀ hp (n:=6)],h.count,?_,?_⟩
  · intro i k
    apply (R.scaled_entry h.fits hY i (slot h.inj k)).trans
    linarith only [(R.amount_bound h.high (slot h.inj k)).2,add_one_le_exp (2*b^6+3),
      one_le_pow₀ hp (n:=6)]
  rw [R.as_scaled h.chosen h.inj X hY]
  apply le_trans _ h.det
  apply exp_monotone
  linarith only [pow_le_pow_right₀ hp (by decide : 4 ≤ 6),one_le_pow₀ hp (n:=6)]

lemma variable_size (u : Pos j) : R.length (slot h.inj u) ≤ (T p:ℝ)^2 := by
  have ht : 1 ≤ (T p:ℝ) := by rw [← time_eq]; exact one_le_exp (by linarith only [h.large])
  rcases R.active_slot h.chosen h.inj u with hm|⟨r,hm⟩
  · rw [hm,R.length_mon,extent,one_mul]
    exact one_le_pow₀ ht
  rw [hm,R.length_mon,extent,extent,R.lengths,R.lengths,sq]

lemma raw_det :
    ((left (slot h.inj) (quadratics X)).det.natAbs:ℝ) ≤ exp (56*(3*P p)) := by
  rw [← Int.cast_natCast,← Int.abs_eq_natAbs,Int.cast_abs,Int.cast_det]
  apply small_det (by linarith only [h.large]) h.count
  intro i k
  apply (R.raw_entry h.fits i (slot h.inj k)).trans
  apply (mul_le_mul (by linarith only [h.large,add_one_le_exp (P p)] : 3 ≤ exp (P p))
    (h.variable_size k) (R.length_pos _).le (exp_pos _).le).trans
  rw [← time_eq,← exp_nat_mul,← exp_add,exp_le_exp]
  norm_num
  linarith only

lemma small : 6*sigma p ≤ 1 := by
  rw [sigma,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
  linarith only [h.high,(E_size h.high).1,add_one_le_exp (E p)]

end Valid
end CoeffRow
end DN
end FourTerm
