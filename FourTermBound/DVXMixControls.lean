module

public import FourTermBound.DVXMixSlice
public import FourTermBound.DVXDiffControls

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

/-- The local functions of the slice estimate at order three in the form
that tests on a two-step space have: bounded by one, and within `ε₁` of a
combination, with weights of total at most `W`, of functions that after one
differencing are close to combinations of exponential phases. -/
def MixTest (m : ℕ) (W L ε ε₁ : ℝ) (A : Pt m → ℂ) : Prop :=
  (∀ z, ‖A z‖ ≤ 1) ∧ MixHull m W L ε ε₁ A

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {h : Pt I.n → ℝ}

/-- One function dominates the slice means against all local functions of
the class `MixTest`. -/
theorem mix_controls (b : ℝ) {W L ε ε₁ : ℝ} (hW : 0 ≤ W) (hε₁ : 0 ≤ ε₁)
    (V : Progressions A.total) (hh : ∀ x, |h x| ≤ level b) :
    Controls (I:=A.box) (H.law call) (MixTest A.total W L ε ε₁) (wavy h) V
      (cubicSmoothed b (W * Real.sqrt L)
        (W * Real.sqrt ((2:ℝ)^A.total * ε) + ε₁) V h) := by
  refine fun R _ => ⟨mul_nonneg (level_pos b).le
    (add_nonneg (mul_nonneg (mul_nonneg hW (Real.sqrt_nonneg _)) (octRoot_nonneg V _))
      (add_nonneg (mul_nonneg hW (Real.sqrt_nonneg _)) hε₁)),fun χ hχ => ?_⟩
  change ‖cavg V.support (fun z => (h (R.R.site z):ℂ) * χ z)‖ ≤ _
  have hL' : ((level b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (level_pos b).ne'
  have he (z : Pt A.total) : (h (R.R.site z):ℂ) * χ z =
      ((level b : ℝ) : ℂ) * (((h (R.R.site z) / level b : ℝ) : ℂ) * χ z) := by
    rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hL']
  have hF : ∀ v ∈ V.support, |h (R.R.site v) / level b| ≤ 1 := by
    intro v _
    rw [abs_div,abs_of_pos (level_pos b),div_le_one (level_pos b)]
    exact hh _
  have hs := mix_slice V (fun z => h (R.R.site z) / level b) zero_le_one hF hχ.2
  have hs' : ‖cavg V.support (fun z => ((h (R.R.site z) / level b : ℝ) : ℂ) * χ z)‖ ≤
      W * Real.sqrt L * octRoot V (fun z => h (R.R.site z) / level b) +
        (W * Real.sqrt ((2:ℝ)^A.total * ε) + ε₁) := by
    refine hs.trans_eq ?_
    ring
  rw [cavg.congr (fun z _ => he z),cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (level_pos b)]
  exact mul_le_mul_of_nonneg_left hs' (level_pos b).le

/-- The slice estimate at order three, uniformly in the slice, for the class
`MixTest`: for a function that is quiet against the twists times the tests
with one central coordinate, one function with small mean dominates the
slice means against every local function of the class, on every slice. The
sizes are free parameters, subject to the numerical conditions listed. -/
theorem mix_uniform {W L ε ε₁ ε₀ r c θ : ℝ} (hW : 0 ≤ W) (hε₁ : 0 ≤ ε₁) (hb : B p ≤ b)
    (hcmp : H.Comparison call (b^32)) (hh : ∀ x, |h x| ≤ level b)
    (hc : (10:ℝ)^600 ≤ c) (hn : 0 < I.n) (hi : (I.n:ℝ) ≤ c)
    (hq : Quiet I.sites (TwistTest A ((b^32)^60) (4*c^185)) θ h)
    (hθ : θ < (4:ℝ)^I.n * exp (-(c^172))) (hr : 0 ≤ r)
    (hρ : ((4:ℝ)^I.n)^128 * (2 * exp (-(c^40)/16)) ≤ r^16) (hε₀ : 0 < ε₀)
    (hκ : ((4:ℝ)^A.total)^4 * (exp (-(b^32)) + exp ((b^32)^60) * r) ≤ ((ε₀^2)^2)^2)
    (hbill : level b * (W * Real.sqrt L * ε₀ +
      (W * Real.sqrt ((2:ℝ)^A.total * ε) + ε₁)) ≤ exp (-(b^29))) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^4)) ∧
      ∀ V, DI.Slice b A.box V → Controls (I:=A.box) (H.law call)
        (MixTest A.total W L ε ε₁) (wavy h) V u := by
  apply uniform_at_scale (A.big.trans hb) (A.parameters.dim call |>.trans hb)
  · intro R _ χ hχ z _
    change ‖(h (R.R.site z):ℂ) * χ z‖ ≤ _
    have h1 : ‖χ z‖ ≤ 1 := hχ.1 z
    have h2 : ‖((h (R.R.site z) : ℝ) : ℂ)‖ = |h (R.R.site z)| := by
      rw [Complex.norm_real,Real.norm_eq_abs]
    rw [norm_mul,h2]
    exact (mul_le_mul (hh _) h1 (norm_nonneg _) (level_pos b).le).trans_eq (mul_one _)
  exact fun X hw => ⟨_,mix_controls H call b hW hε₁ X hh,
    (cubic_slice_quiet H call (mul_nonneg hW (Real.sqrt_nonneg _))
      (add_nonneg (mul_nonneg hW (Real.sqrt_nonneg _)) hε₁) hε₀ hcmp hw hc hn hi
      (by positivity) hh hq hθ hr hρ hκ).trans hbill⟩

end DX
end FourTerm
