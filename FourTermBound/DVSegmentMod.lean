module

public import FourTermBound.DVScalarForecast
public import FourTermBound.DVModularSlice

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


open LiftLaw
namespace Segment
variable (J : Segment A b) (R : Drawn A) (h : RealSize p A.a)

variable (call : Call p C δ w t I f U) (hg : R.Good)
    (x : Pt I.n) (u : Pt A.small.n) (v : Pt A.large.n)

include call hg in
lemma suitable : DQ.Suitable (J.raw R) b (rank p) := by
  have hR := (call.forecast.labels A.a _ _ _ A.outputs A.inputs (empty_group C t)).1
  refine ⟨?_,hR,J.good R hg⟩
  have hx := A.big.trans J.room
  have hv := call.forecast.base A.a _ A.outputs A.inputs
  have hl : 0 ≤ log (1/t) := log_nonneg ((le_div_iff₀ call.target).mpr (by simpa using call.below))
  have h₂ : 0 < FourTerm.gap p := (exp_pos _).trans_le call.forecast.gapLo
  have h₃ : 0 ≤ log (1/FourTerm.gap p) := log_nonneg
    ((le_div_iff₀ h₂).mpr (by linarith only [call.forecast.gapHi]))
  have hs : log (J.V.step:ℝ) ≤ b :=
    (log_le_iff_le_exp (by exact_mod_cast J.V.positive)).mpr J.fits.step
  rw [← A.vars_eq,Chart.total,Nat.cast_add] at hv
  change (A.longs:ℝ)+I.n+A.a+(0:ℕ)+(0:ℕ)+A.actual+log (J.V.step:ℝ) ≤ b^3
  rw [Nat.cast_zero]
  linarith only [hv,hl,h₃,hs,(Nat.cast_le.mpr A.outputs : (A.a:ℝ) ≤ d),
    power_step hx (by decide : 1 < 3),pow_one b,hx,J.room]

include call hg in
theorem modular_cap : |J.modularMass R x u v| ≤ exp (b^12) := by
  have hn : 0 ≤ J.modularMass R x u v := by
    rw [modularMass,DQ.System.load,DQ.System.filterMean]
    apply mul_nonneg (by positivity)
    apply avg.nonneg
    intro i _
    split <;> simp
  rw [abs_of_nonneg hn]
  exact (J.raw R).at_step (J.suitable R call hg) A.big J.room _ _ _ _

end Segment
end DN
end FourTerm
