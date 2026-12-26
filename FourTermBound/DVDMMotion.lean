module

public import FourTermBound.DVDMIntegrated
public import FourTermBound.DVDMReadPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local MeasureTheory
attribute [local irreducible] B P T rank E K
namespace DT
variable {p d m k C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {S : Setup p w U m k}
    {O : Outputs S} {M : Modular O} {f : Pt I.n → ℝ}



open Filter
variable {D : Vec O.a → ℝ}

lemma coarsen {x a b z : ℝ} (ha : 0 < a) (hb : 1 ≤ a*b) (hz : 0 ≤ z)
    (h : a*x ≤ z) : x ≤ z*b := by
  apply le_of_mul_le_mul_left _ ha
  rw [mul_left_comm a z b]
  exact h.trans (le_mul_of_one_le_right hz hb)

/-- Translate the original chart, bound by the active-site count,
then integrate in the target variables. The shifts realizing the
translations need no regularity, even as a function of the target. -/
theorem Motion.output (h : Motion O) (call : Call p C δ w t I f U) :
    OutputComparison O := by
  intro D hd hc hl hi hi'
  have hb := call.forecast.large
  have hu : chartProb S ≤ S.μ*exp (B p^5) := S.upper
  have hp : 0 < reach (B p) := exp_pos _
  have ha := O.dims
  have ho : (O.a:ℝ) ≤ B p :=
    (Nat.cast_le.mpr (show O.a ≤ d by omega)).trans call.capacity
  have hh := h.integrated call hd hc hl hi
  have h₀ := (mul_pos S.μ_pos (exp_pos (B p^5))).le
  have hh' := hh.trans (mul_le_mul hu hi' (integral_nonneg hd) h₀)
  have he := coarsen (pow_pos hp O.a) (reach_cost hb ho)
    (mul_nonneg h₀ (exp_pos _).le) hh'
  have h₁ := mul_le_mul_of_nonneg_right hu (exp_pos (-(2*E p))).le
  change pulse O D ≤ _
  exact (sub_le_iff_le_add.mp (sub_le_iff_le_add.mp he)).trans
    ((add_le_add (add_le_add le_rfl h₁) le_rfl).trans (read_cost hb S))

end DT
end FourTerm
