module

public import FourTermBound.DVXBillTest

@[expose] public section

/-!
# The slice estimate at order three for the whole class of the bill

Written by Claude (step C2 for `SampleContacts`). `mix_uniform` at the sizes of
the bill, stated for the class `BillTest`.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {h : Pt I.n → ℝ}

/-- The slice estimate of DP at `j = 3` for a function that is quiet against
twists times tests: one function with small mean under the sampling law
dominates, on every slice and against every function of the class `BillTest`,
the slice mean of the function. -/
theorem cubic_wide (hb : B p ≤ b) (hcmp : H.Comparison call (b^32))
    (hh : ∀ x, |h x| ≤ level b) (hn : 0 < I.n) (hi : (I.n:ℝ) ≤ b)
    (hq : Quiet I.sites (TwistTest A ((b^32)^60) (4*(b^49)^185)) (rate b) h) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^4)) ∧
      ∀ V, DI.Slice b A.box V → Controls (I:=A.box) (H.law call)
        (BillTest A.total b) (wavy h) V u := by
  have hbig : (10:ℝ)^600 ≤ b := (chart_huge A.big).trans hb
  have ht : (A.total:ℝ) ≤ b := (A.parameters.dim call).trans hb
  exact mix_uniform H call (W := exp (14*b*(2*b^29)))
    (L := 4 * exp (14*b*(60*b^30)) + 2) (ε := 4 * exp (-(60*b^30)))
    (ε₁ := exp (-(2*b^29))) (ε₀ := exp (-(430*b^31))) (r := exp (-(2*b^1920)))
    (c := b^49) (θ := rate b) (exp_pos _).le (exp_pos _).le hb hcmp hh (bill_c hbig) hn
    (hi.trans (bill_self hbig)) hq (bill_theta I.n hbig) (exp_pos _).le (bill_rho hbig hi)
    (exp_pos _) (bill_kappa hbig ht) (bill_main hbig ht)

end DX

end FourTerm
