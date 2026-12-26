module

public import FourTermBound.DVXAffine2Slice
public import FourTermBound.DVXAffineReturn

@[expose] public section

/-!
# The affine models along the samples, with free sizes

Written by Claude (step C1 for `SampleContacts`, second form). `Affine2` is
a real model at order two whose twist budget `r`, level `L` and rate `ρ` are
free. `affine_return2` is `affine_return` for such a model: one function
with small mean dominates, on every slice at scale `s` and against
every exponential phase, the slice mean of the function minus its model
(the net of slices has scale `s₁` and the statement holds at every slice
scale `s ≤ s₁ / 100`).
The two parts of the mean are hypotheses (`he₁` for the quiet part, `he₂`
for the discarded part). The discarded part is compared with the whole box
at the slice scale (`DP.magnify`) and the whole box with the sites through
the density bound at a scale `b₀` of its own (`LiftLaw.Single`), so that the
power `23` of the density bound falls on `b₀` and not on the slice scale.
`affine_on_atoms2` is the same for the sampling rule of an atlas.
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

variable {p d C : ℕ} {w t δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}

/-- Real DP models at `j = 2` with a free twist budget, level and rate. -/
abbrev Affine2 (A : Chart p w U) (r L ρ : ℝ) (a₀ : Pt I.n → ℝ) :=
  Model I.sites L ρ (oriented (TwistPhase A r)) (Quiet I.sites (TwistPhase A r) ρ) a₀

theorem affine2_exists (A : Chart p w U) {r L ρ : ℝ} (hL : 0 < L) (hρ : 0 < ρ)
    {a₀ : Pt I.n → ℝ} (ha : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    Nonempty (Affine2 A r L ρ a₀) :=
  local_model ⟨_,I.origin⟩ hL hρ (fun _ ht => ht.bound) ha

section lift
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {a₀ : Pt I.n → ℝ} {r L ρ κ ε s s₁ b₀ e₁ e₂ : ℝ}

/-- The discarded part of a model along the samples, on the whole box
magnified to the slice scale `s`. -/
theorem tail_mean2 (D : Affine2 A r L ρ a₀) (s : ℝ) (hb₀ : 0 ≤ b₀)
    (hs : H.Single call b₀) (hL : 0 < L) (hρ : 0 < ρ)
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    (H.law call).apply (discardedMean (b:=s) A D.R) ≤
      exp (A.total*s) * (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) := by
  have hpos : 0 < 1 + 1/ρ + L := by positivity
  have hh := hs _ (total_slice A.box hb₀) D.R (1 + 1/ρ + L) hpos (D.range hρ hf)
  rw [spatial_set] at hh
  unfold discardedMean
  rw [Rule.mul]
  exact mul_le_mul_of_nonneg_left
    (hh.trans (add_le_add (mul_le_mul_of_nonneg_left D.error (exp_pos _).le) le_rfl))
    (exp_pos _).le

/-- DP (2) at `j = 2` for a real model with free sizes. -/
theorem affine_return2 (D : Affine2 A (κ^60) L ρ a₀) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (A.total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ) (hc : H.Comparison call κ)
    (hb₀ : 0 ≤ b₀) (hsingle : H.Single call b₀) (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^A.total * (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*A.total)*s₁) * (L * ε) + exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (A.total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1) :
    ∃ u, (H.law call).apply u ≤ e₁ + e₂ ∧
      ∀ Q ∈ (H.law call).nodes, ∀ V, DI.Slice s A.box V → ∀ χ, Phase A.total χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt ρ D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  obtain ⟨u,hu,hv⟩ := scaled_uniform H call hs₁ hn hsκ hc hL D.trunc D.small hε hbill
  refine ⟨fun Q => u Q + discardedMean (b:=s) A D.R Q,?_,?_⟩
  · rw [Rule.add]
    exact add_le_add (hu.trans he₁)
      ((tail_mean2 H call D s hb₀ hsingle hL0 hρ hf).trans he₂)
  intro Q hQ V ht χ hχ
  have hh := (hv V (enlarge ht hss) Q hQ).2 χ hχ
  change ‖cavg V.support (fun z => (D.H (Q.R.site z):ℂ) * χ z)‖ ≤ u Q at hh
  have he (z : Pt A.total) :
      ((a₀ (Q.R.site z) - sumAt ρ D.g (Q.R.site z) : ℝ) : ℂ) * χ z =
      (D.H (Q.R.site z) : ℂ) * χ z + (D.R (Q.R.site z) : ℂ) * χ z := by
    have h1 : a₀ (Q.R.site z) - sumAt ρ D.g (Q.R.site z) =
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
variable {a₀ : Pt I.n → ℝ} {L ρ κ ε s s₁ b₀ e₁ e₂ : ℝ}

/-- The same for the actual sampling rule of the atlas. The density bound
is taken at the scale `b₀` and the comparison at the scale `κ`. -/
theorem affine_on_atoms2 (hb₀ : budget p w ≤ b₀) (hE₀ : b₀^100 ≤ E p)
    (hκ : budget p w ≤ κ) (hEκ : κ^100 ≤ E p) (hs₁ : 100 ≤ s₁)
    (hss : s ≤ s₁/100)
    (hn : (((S.actualDensities call).atlas y).total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hL : 1 ≤ L) (hρ : 0 < ρ) (hε : 0 < ε)
    (hbill : (4:ℝ)^((S.actualDensities call).atlas y).total *
      (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2)
    (he₁ : exp ((6+18*((S.actualDensities call).atlas y).total)*s₁) * (L * ε) +
      exp (-(s₁/100)) * L ≤ e₁)
    (he₂ : exp (((S.actualDensities call).atlas y).total*s) *
      (exp (b₀^23) * (1/(2*L)) + (1 + 1/ρ + L) * (2*tol p)) ≤ e₂)
    (hf : ∀ x ∈ I.sites, |a₀ x| ≤ 1)
    (D : Affine2 ((S.actualDensities call).atlas y) (κ^60) L ρ a₀) :
    ∃ u, (S.draw call y).apply u ≤ e₁ + e₂ ∧
      ∀ Q ∈ (S.draw call y).nodes, ∀ V,
        DI.Slice s ((S.actualDensities call).atlas y).box V →
        ∀ χ, Phase ((S.actualDensities call).atlas y).total χ →
        ‖cavg V.support (fun z =>
          ((a₀ (Q.R.site z) - sumAt ρ D.g (Q.R.site z) : ℝ) : ℂ) * χ z)‖ ≤ u Q := by
  have hB : 0 ≤ b₀ := by linarith only [S.reference.big,budget_ge p w,hb₀]
  exact affine_return2 (S.precise call y) call D hs₁ hss hn hsκ
    (S.actual_comparison call y hκ hEκ) hB (S.actual_single call y hb₀ hE₀) hL hρ hε hbill
    he₁ he₂ hf

end atlas

end DX
end FourTerm
