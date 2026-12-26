module

public import FourTermBound.DVXAffineSlice
public import FourTermBound.DVRealTransfer

@[expose] public section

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

section lift
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {a₀ : Pt I.n → ℝ} (D : Affine A b a₀)

/-- DP (2) at `j = 2` for a real affine model: one function with small mean
dominates, on every slice and against every exponential phase in the lifted
variables, the slice mean of the function minus its model. -/
theorem affine_return (hb : B p ≤ b) (hE : b^10000 ≤ E p)
    (hs : H.Single call b) (hc : H.Comparison call (b^32))
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (H.law call).nodes, ∀ V, DI.Slice b A.box V → ∀ χ, Phase A.total χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  obtain ⟨u,hu,hv⟩ := affine_uniform H call hb hc D.trunc D.small
  refine ⟨fun Q => u Q + discardedMean (b:=b) A D.R Q,?_,?_⟩
  · rw [Rule.add]
    exact (add_le_add hu (H.tail_mean call D hb hE hs hf)).trans
      (sum_errors (A.big.trans hb) (by decide) (by decide))
  intro Q hQ V ht χ hχ
  have hh := (hv V ht Q hQ).2 χ hχ
  change ‖cavg V.support (fun z => (D.H (Q.R.site z):ℂ) * χ z)‖ ≤ u Q at hh
  have he (z : Pt A.total) :
      ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z =
      (D.H (Q.R.site z) : ℂ) * χ z + (D.R (Q.R.site z) : ℂ) * χ z := by
    have h1 : a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) =
        D.H (Q.R.site z) + D.R (Q.R.site z) := by
      linarith only [D.spec (Q.R.site z)]
    rw [h1,Complex.ofReal_add,add_mul]
  have hR : avg V.support (fun z => ‖(D.R (Q.R.site z) : ℂ) * χ z‖) =
      avg V.support (fun z => |D.R (Q.R.site z)|) :=
    avg.congr fun z _ => by
      rw [norm_mul,hχ.unit z,mul_one,Complex.norm_real,Real.norm_eq_abs]
  rw [cavg.congr (fun z _ => he z),cavg.add]
  exact (norm_add_le _ _).trans (add_le_add hh
    ((cavg.norm_le_avg _ _).trans (hR.trans_le (tail_slice ht D.R Q))))

end lift

section atlas
variable (S : Atlas p w U) (call : Call p C δ w t I f U) (y : Center U)

/-- The same for the actual sampling rule of the atlas. -/
theorem affine_on_atoms (hb : budget p w ≤ b) (hE : b^10000 ≤ E p)
    {a₀ : Pt I.n → ℝ} (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1)
    (D : Affine ((S.actualDensities call).atlas y) b a₀) :
    ∃ u, (S.draw call y).apply u ≤ exp (-(b^3)) ∧
      ∀ Q ∈ (S.draw call y).nodes, ∀ V,
        DI.Slice b ((S.actualDensities call).atlas y).box V →
        ∀ χ, Phase ((S.actualDensities call).atlas y).total χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt (rate b) D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  have hh := (budget_ge p w).trans hb
  have hx : 1 ≤ b := by linarith only [S.reference.big,hh]
  have hs := S.actual_single call y hb
    ((pow_le_pow_right₀ hx (by decide : 100 ≤ 10000)).trans hE)
  have hu : (b^32)^100 ≤ E p := by
    rw [← pow_mul]
    exact (pow_le_pow_right₀ hx (by decide)).trans hE
  have hc := S.actual_comparison call y
    (hb.trans (le_self_pow₀ hx (by decide : (32:ℕ) ≠ 0))) hu
  exact affine_return (S.precise call y) call D hh hE hs hc hf

end atlas

end DX
end FourTerm
