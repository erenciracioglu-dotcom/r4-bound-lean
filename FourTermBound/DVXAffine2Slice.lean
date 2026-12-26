module

public import FourTermBound.DVXAffineSlice

@[expose] public section

/-!
# The affine slice estimate with free sizes

Written by Claude (step C1 for `SampleContacts`, second form). The files
`DVXAffineTests` and `DVXAffineSlice` state DP at order two with the sizes of
the order one files: one parameter `b` gives the level `exp (b^24)`, the
rate `exp (-(b^9000))`, the comparison scale `b^32` and the slice scale `b`.
The count of the sizes for `SampleContacts` needs them apart. Here the
level `L`, the rate `ρ`, the comparison scale `κ` and the scale `s₁` of the
net of slices are free, and the bills are hypotheses:

* `scaled_tests`: the ambient condition of the comparison at scale `κ` for a
  function that is quiet against twists at budget `κ^60` times phases;
* `scaled_slice`: on one slice at scale `κ`, the dominating function has
  mean at most `L * ε`, when `4^n * (exp (-κ) + exp (κ^60) * 2^n * ρ^2)` is
  at most `ε^4`;
* `scaled_uniform`: one function for all slices at scale `s₁ / 100`, by the
  net of slices at scale `s₁ ≤ κ` (`DP.simultaneous`).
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

section tests
variable {h : Pt I.n → ℝ} {L ρ r κ : ℝ}

/-- A site function divided by a level. -/
def scaledTest (L : ℝ) (h : Pt I.n → ℝ) (z : Pt I.n) : ℂ := ↑(h z / L)

lemma scaled_cap (hL : 0 < L) (hh : ∀ z, |h z| ≤ L) (z : Pt I.n) :
    ‖scaledTest (I:=I) L h z‖ ≤ 1 := by
  rw [scaledTest,Complex.norm_real,Real.norm_eq_abs,abs_div,abs_of_pos hL,div_le_one hL]
  exact hh z

/-- A quiet function, divided by its level, against a twist times a phase. -/
lemma scaled_quiet (hL : 1 ≤ L) (hq : Quiet I.sites (TwistPhase A r) ρ h)
    {τ χ : Pt I.n → ℂ} (hτ : Twist A r τ) (hχ : Phase I.n χ) :
    ‖cavg I.sites (fun z => scaledTest (I:=I) L h z * τ z * χ z)‖ ≤ ρ := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have he (z) : scaledTest (I:=I) L h z * τ z * χ z =
      (↑(L⁻¹):ℂ)*((τ z * χ z)*(h z:ℂ)) := by
    rw [scaledTest,Complex.ofReal_div,Complex.ofReal_inv]
    ring
  simp only [he,cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hL0)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hL)).trans
    (hq _ ⟨τ,χ,hτ,hχ,fun _ => rfl⟩)

lemma scaled_twisted (hL : 0 < L) (hh : ∀ z, |h z| ≤ L) {τ : Pt I.n → ℂ}
    (hτ : Twist A r τ) (z : Pt I.n) (hz : z ∈ I.sites) :
    ‖scaledTest (I:=I) L h z * τ z‖ ≤ 1 :=
  (norm_mul_le _ _).trans
    ((mul_le_mul (scaled_cap hL hh z) (hτ.1 z hz) (norm_nonneg _) zero_le_one).trans_eq
      (mul_one 1))

/-- The ambient condition of the comparison at order two and scale `κ`, for a
function that is quiet against the twists at budget `κ^60` times phases. -/
theorem scaled_tests (hL : 1 ≤ L) (hh : ∀ z, |h z| ≤ L)
    (hq : Quiet I.sites (TwistPhase A (κ^60)) ρ h) :
    Tests A 2 κ (fun _ => scaledTest (I:=I) L h) (2^I.n * (ρ * ρ)) := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  intro τ ht
  unfold spatialScore
  rw [square_avg (spatialBox I) (fun s z => scaledTest (I:=I) L h z * τ s z),spatial_set]
  refine box_square_bound I (fun z => scaledTest (I:=I) L h z * τ ∅ z)
    (fun z => scaledTest (I:=I) L h z * τ {0} z)
    (fun z => scaledTest (I:=I) L h z * τ {1} z)
    (fun z => scaledTest (I:=I) L h z * τ univ z) ?_ ?_ ?_ ?_
  · exact fun z hz => scaled_twisted hL0 hh (ht {0}) z hz
  · exact fun z hz => scaled_twisted hL0 hh (ht {1}) z hz
  · exact fun χ hχ => scaled_quiet hL hq (ht ∅) hχ
  · exact fun χ hχ => scaled_quiet hL hq (ht univ) hχ

end tests

variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {h : Pt I.n → ℝ} {L ρ κ ε : ℝ}

/-- The dominating function of the affine slice estimate, at a free level. -/
def scaledSmoothed (L : ℝ) (V : Progressions A.total) (h : Pt I.n → ℝ) (R : Drawn A) : ℝ :=
  L * Real.sqrt (Real.sqrt
    ((4:ℝ)^A.total * quadMean V (fun z => h (R.R.site z) / L)))

/-- One function dominates the slice means against all exponential phases. -/
theorem scaled_controls (hL : 0 < L) (V : Progressions A.total) (h : Pt I.n → ℝ) :
    Controls (I:=A.box) (H.law call) (Phase A.total) (wavy h) V (scaledSmoothed L V h) := by
  refine fun R _ => ⟨mul_nonneg hL.le (Real.sqrt_nonneg _),fun χ hχ => ?_⟩
  change ‖cavg V.support (fun z => (h (R.R.site z):ℂ) * χ z)‖ ≤ _
  have hL' : ((L : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have he (z : Pt A.total) : (h (R.R.site z):ℂ) * χ z =
      ((L : ℝ) : ℂ) * (((h (R.R.site z) / L : ℝ) : ℂ) * χ z) := by
    rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hL']
  rw [cavg.congr (fun z _ => he z),cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hL]
  exact mul_le_mul_of_nonneg_left
    (fourth_root (norm_nonneg _) (slice_fourth V (fun z => h (R.R.site z) / L) hχ))
    hL.le

/-- The order two score of a scaled test is the rule mean of the
parallelogram averages on the slice. -/
lemma scaled_sample (V : Progressions A.total) (h : Pt I.n → ℝ) :
    (H.score (j:=2) call V (fun _ => scaledTest (I:=I) L h)).re =
      (H.law call).apply (fun R => quadMean V (fun z => h (R.R.site z) / L)) := by
  rw [LiftLaw.score,Rule.re]
  refine Rule.congr _ fun R _ => ?_
  exact (congrArg Complex.re (quadMean_cube V (fun z => h (R.R.site z) / L))).trans
    (Complex.ofReal_re _)

/-- DP at `j = 2`, on one slice at the comparison scale, with the bill as a
hypothesis. -/
theorem scaled_slice (hc : H.Comparison call κ) (hv : DI.Slice κ A.box V) (hL : 1 ≤ L)
    (hh : ∀ z, |h z| ≤ L) (hq : Quiet I.sites (TwistPhase A (κ^60)) ρ h) (hε : 0 < ε)
    (hbill : (4:ℝ)^A.total * (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2) :
    (H.law call).apply (scaledSmoothed L V h) ≤ L * ε := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  have hx := hc 2 (by decide) V hv _ (fun _ => scaled_cap hL0 hh) _ (scaled_tests hL hh hq)
  have he := (Complex.re_le_norm _).trans hx
  rw [scaled_sample] at he
  have h4 : (H.law call).apply (fun R => (4:ℝ)^A.total *
      quadMean V (fun z => h (R.R.site z) / L)) ≤ (ε^2)^2 := by
    rw [Rule.mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hbill
  have hr := root_moment (H.law call) hε
    (fun R => mul_nonneg (by positivity) (quadMean_nonneg V _)) h4
  have hu : (H.law call).apply (scaledSmoothed L V h) = L * (H.law call).apply
      (fun R => Real.sqrt (Real.sqrt
        ((4:ℝ)^A.total * quadMean V (fun z => h (R.R.site z) / L)))) :=
    Rule.mul _ _ _
  rw [hu]
  exact mul_le_mul_of_nonneg_left hr hL0.le

/-- DP at `j = 2`, uniformly in the slice: one function dominates the slice
means of a quiet function against every exponential phase on every slice at
scale `s₁ / 100`. Its mean is the per-slice bound times the size of the net
at scale `s₁`, plus the loss of the net. -/
theorem scaled_uniform {s₁ : ℝ} (hs : 100 ≤ s₁) (hn : (A.total:ℝ) ≤ s₁) (hsκ : s₁ ≤ κ)
    (hc : H.Comparison call κ) (hL : 1 ≤ L) (hh : ∀ z, |h z| ≤ L)
    (hq : Quiet I.sites (TwistPhase A (κ^60)) ρ h) (hε : 0 < ε)
    (hbill : (4:ℝ)^A.total * (exp (-κ) + exp (κ^60) * (2^I.n * (ρ * ρ))) ≤ (ε^2)^2) :
    ∃ u, (H.law call).apply u ≤
        exp ((6+18*A.total)*s₁) * (L * ε) + exp (-(s₁/100)) * L ∧
      ∀ V, DI.Slice (s₁/100) A.box V → Controls (I:=A.box) (H.law call)
        (Phase A.total) (wavy h) V u := by
  have hL0 : 0 < L := lt_of_lt_of_le one_pos hL
  refine simultaneous (I:=A.box) hs hn hL0.le (mul_nonneg hL0.le hε.le) ?_
    (fun W hw => ⟨_,scaled_controls H call hL0 W h,
      scaled_slice H call hc (enlarge hw hsκ) hL hh hq hε hbill⟩)
  intro R _ χ hχ z _
  change ‖(h (R.R.site z):ℂ) * χ z‖ ≤ _
  have h1 : ‖χ z‖ = 1 := hχ.unit z
  have h2 : ‖((h (R.R.site z) : ℝ) : ℂ)‖ = |h (R.R.site z)| := by
    rw [Complex.norm_real,Real.norm_eq_abs]
  rw [norm_mul,h1,mul_one,h2]
  exact hh _

end DX
end FourTerm
