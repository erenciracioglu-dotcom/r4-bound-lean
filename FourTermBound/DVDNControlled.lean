module

public import FourTermBound.DVDNFrame

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DN
variable {n : ℕ} {τ : ℝ} {δ : Fin n → ℝ}

attribute [local irreducible] K E B P T
variable {p : ℕ} {I : Box}

variable {q : ℕ}

open Grid DT DS

namespace Frame
variable (F : Frame p I) (J : LongSlice p q I.n) (L : LongSlice p q 32)

lemma narrow : Narrow (tau (B p)) F.A := F.regular.narrow

theorem inside (hb : 100 ≤ B p) {s : Vec I.n} {e : Vec 32}
    (hs : UnitBox s) (he : UnitBox e) (i : Fin I.n) :
    0 < (F.plane J L).image s e i ∧ (F.plane J L).image s e i < 1 := by
  rw [F.image J L]
  have ht : 0 < tau (B p) := exp_pos _
  have hr : |(0:ℝ)| ≤ tau (B p)/25 := by rw [abs_zero];positivity
  simpa only [add_zero,atReal,root] using F.narrow.inside ht i (F.tail_le i) (J.range hb hs)
    (L.range hb he) (F.hx i) (F.hz i) hr

lemma row (hb : 100 ≤ B p) (i : Fin I.n) :
    ∑ j, |(F.plane J L).A⁻¹ i j| ≤ exp (B p^11) :=
  F.narrow.stretch_row hb J.lo i

theorem jac (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p) :
    (F.plane J L).jac ≤ exp (B p^13) := by
  rw [Plane.jac,← Ring.inverse_eq_inv,← Matrix.det_nonsing_inv]
  exact (det_bound (exp_pos _).le (F.row J L hb)).trans (jac_cost hb hn)

theorem controlled (hb : 100 ≤ B p) (hn : (I.n:ℝ) ≤ B p) :
    Plane.Controlled p (F.plane J L) := by
  have hp (j) := (exp_pos _).trans_le (J.lo j)
  have ht : 0 < tau (B p) := exp_pos _
  have ht' : tau (B p) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  refine ⟨F.narrow.stretch_det ht hp,F.narrow.stretch_small ht ht' hp (J.hi hb),
    fun i => (F.row J L hb i).trans ?_,F.jac J L hb hn⟩
  exact exp_le_exp.mpr (pow_le_pow_right₀ (by linarith only [hb]) (by decide))

end Frame
end DN
end FourTerm
