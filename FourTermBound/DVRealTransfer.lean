module

public import FourTermBound.DVTrackedSingle
public import FourTermBound.DVScalarAtom
public import FourTermBound.DVScalarUniform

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

namespace LiftLaw
open DP
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {Atom Good : (Pt I.n → ℝ) → Prop}
  {a₀ : Pt I.n → ℝ} (D : Scalar A b a₀)

theorem scalar_return (hb : B p ≤ b) (hE : b^10000 ≤ E p)
    (hs : H.Single call b) (hc : H.Comparison call (b^32))
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (H.law call).nodes, ∀ V, DI.Slice b A.box V →
        |avg V.support (fun z => a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z))| ≤ u Q := by
  obtain ⟨u,hu,hv⟩ := H.scalar_uniform call hb hc D.trunc D.small
  refine ⟨fun Q => u Q + discardedMean (b:=b) A D.R Q,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu (H.tail_mean call D hb hE hs hf)).trans
      (sum_errors (A.big.trans hb) (by decide) (by decide))
  intro Q hQ V ht
  have hh := (hv V ht Q hQ).2 () trivial
  change ‖cavg V.support (fun z => (D.H (Q.R.site z):ℂ))‖ ≤ u Q at hh
  rw [cavg.cast,Complex.norm_real,Real.norm_eq_abs] at hh
  have he (x) : a₀ x - sumAt (rate b) D.g x = D.H x + D.R x :=
    by linarith only [D.spec x]
  simp only [he,avg.add]
  exact (abs_add_le _ _).trans
    (add_le_add hh ((avg.abs_le_avg _ _).trans (tail_slice ht D.R Q)))

end LiftLaw

namespace Atlas
open LiftLaw DP
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

theorem model_on_atoms (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    {a₀ : Pt I.n → ℝ} (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1)
    (D : Scalar ((S.actualDensities call).atlas y) b a₀) :
    ∃ u, (S.draw call y).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (S.draw call y).nodes, ∀ V, DI.Slice b ((S.actualDensities call).atlas y).box V →
        |avg V.support (fun z => a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z))| ≤ u Q := by
  have hh := (budget_ge p w).trans hb
  have hx : 1 ≤ b := by linarith only [S.reference.big,hh]
  have hs := S.actual_single call y hb ((pow_le_pow_right₀ hx (by decide : 100 ≤ 10000)).trans hE)
  have hu : (b^32)^100 ≤ E p := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hx (by decide)).trans hE
  have hc := S.actual_comparison call y (hb.trans (le_self_pow₀ hx (by decide : (32:ℕ) ≠ 0))) hu
  exact (S.precise call y).scalar_return call D hh hE hs hc hf

end Atlas
end DN
end FourTerm
