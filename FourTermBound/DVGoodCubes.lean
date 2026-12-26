module

public import FourTermBound.DVDNLayout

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
variable {j : ℕ}
open Cubes Cubes.Count

variable (D : Products p A.a (DS.rest p A.a)) {V : Progressions A.total}

theorem good_cubes (call : Call p C δ w t I f U) (hj : j ≤ 3)
    (hv : DI.Slice b A.box V) (hb : B p ≤ b) (hb' : b^3 ≤ P p) :
    freq (cubes j V) (fun X => ¬ (A.layout D hj).Good hj b X) ≤ exp (-3*b) := by
  have ha : (A.a:ℝ) ≤ exp b := (Nat.cast_le.mpr A.outputs).trans
    (call.capacity.trans (hb.trans (by linarith only [add_one_le_exp b])))
  have ht : exp (b^3) ≤ T p := by
    rw [← le_log_iff_exp_le (time_pos p)]
    rw [P] at hb'
    exact hb'
  exact (A.layout D hj).failure hv (A.big.trans hb) hj ht ha

/-- DOcount §2 with the designated axes of the DN law, uniform in
the fixed positions of the pairs and in all eligible slices. -/
theorem long_cubes (call : Call p C δ w t I f U) (hj : j ≤ 3)
    (hv : DI.Slice (budget p w) A.box V) :
    freq (cubes j V) (fun X => ¬ (A.layout D hj).Good hj (budget p w) X) ≤
      exp (-3*budget p w) := by
  have hb : 1 ≤ budget p w := by linarith only [budget_ge p w,A.big]
  have he : 1 ≤ E p := (one_le_pow₀ hb).trans call.late.dr
  apply A.good_cubes D call hj hv (budget_ge _ _)
  exact (pow_le_pow_right₀ hb (by decide : 3 ≤ 200000)).trans
    (call.late.dr.trans ((le_self_pow₀ he (by decide : (2:ℕ) ≠ 0)).trans call.late.size.1))

end Chart
end DN

end FourTerm
