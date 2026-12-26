module

public import FourTermBound.DVXCubeReal
public import FourTermBound.DVXAffineTests
public import FourTermBound.DVXCubicSlice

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
variable {h : Pt I.n → ℝ}

/-- The real part of a twist is a twist at the same budget. -/
lemma twist_re {τ : Pt I.n → ℂ} {r : ℝ} (hτ : Twist A r τ) :
    Twist A r (fun x => ((τ x).re : ℂ)) := by
  have hτ' := hτ
  unfold Twist at hτ' ⊢
  beta_reduce
  refine ⟨fun x hx => ?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_re_le_norm _).trans (hτ'.1 x hx)
  · rcases hτ'.2 with h1 | ⟨hs,q,hq,hqe,hl⟩
    · left
      intro x hx
      rw [h1 x hx,Complex.one_re,Complex.ofReal_one]
    · right
      refine ⟨fun x hx hne => hs x hx fun h0 => hne ?_,q,hq,hqe,?_⟩
      · rw [h0,Complex.zero_re,Complex.ofReal_zero]
      · intro x hx y hy hm s hs0 h1 h2
        refine le_trans ?_ (hl x hx y hy hm s hs0 h1 h2)
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_re]
        exact Complex.abs_re_le_norm _

/-- The imaginary part of a twist is a twist at the same budget. -/
lemma twist_im {τ : Pt I.n → ℂ} {r : ℝ} (hr : 0 ≤ r) (hτ : Twist A r τ) :
    Twist A r (fun x => ((τ x).im : ℂ)) := by
  have hτ' := hτ
  unfold Twist at hτ' ⊢
  beta_reduce
  refine ⟨fun x hx => ?_,?_⟩
  · rw [Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans (hτ'.1 x hx)
  · right
    rcases hτ'.2 with h1 | ⟨hs,q,hq,hqe,hl⟩
    · refine ⟨fun x hx hne => absurd ?_ hne,1,Nat.one_pos,?_,?_⟩
      · rw [h1 x hx,Complex.one_im,Complex.ofReal_zero]
      · rw [Nat.cast_one]
        exact one_le_exp hr
      · intro x hx y hy _ s hs0 _ _
        rw [h1 x hx,h1 y hy,sub_self,norm_zero]
        exact mul_nonneg (exp_pos _).le hs0
    · refine ⟨fun x hx hne => hs x hx fun h0 => hne ?_,q,hq,hqe,?_⟩
      · rw [h0,Complex.zero_im,Complex.ofReal_zero]
      · intro x hx y hy hm s hs0 h1 h2
        refine le_trans ?_ (hl x hx y hy hm s hs0 h1 h2)
        rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← Complex.sub_im]
        exact Complex.abs_im_le_norm _

/-- A twist times a test with one central coordinate: the atoms of the
model at order three. -/
def TwistTest (A : Chart p w U) (r l : ℝ) (u : Pt I.n → ℂ) : Prop :=
  ∃ (τ : Pt I.n → ℂ) (m : ℕ) (F : Test m 1) (g : Orbit I.n m 1),
    Twist A r τ ∧ Data F l ∧ ∀ x, u x = τ x * ((g.test F x : ℝ) : ℂ)

/-- The twisted average over the 3-cubes of the box is controlled by the
normalized 3-cube sum of the zero extension of the last twisted function. -/
theorem score_cube (g τ : Face 3 → Pt I.n → ℂ)
    (hg : ∀ s, ∀ x ∈ I.sites, ‖g s x * τ s x‖ ≤ 1) :
    ‖spatialScore I g τ‖^16 ≤ ((4:ℝ)^I.n)^128 *
      (cubeSum (lift I (fun x => g univ x * τ univ x)) /
        (Fintype.card (DG.Padded I) : ℝ)^4) := by
  unfold spatialScore
  rw [cube_avg (spatialBox I) (fun s x => g s x * τ s x),spatial_set]
  exact box_cube_bound I (fun s x => g s x * τ s x) hg

/-- The ambient condition of DO at order three for a function that is quiet
against the twists times the tests with one central coordinate. The
budget `β` of the comparison, the budget `c` of the inverse theorem, the
quietness `θ` and the bound `r` are left free. -/
theorem cubic_tests {β c θ r : ℝ} (hc : (10:ℝ)^600 ≤ c) (hn : 0 < I.n)
    (hi : (I.n:ℝ) ≤ c) (hβ : 0 ≤ β) (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (TwistTest A (β^60) (4*c^185)) θ h)
    (hθ : θ < (4:ℝ)^I.n * exp (-(c^172))) (hr : 0 ≤ r)
    (hρ : ((4:ℝ)^I.n)^128 * (2 * exp (-(c^40)/16)) ≤ r^16) :
    Tests A 3 β (fun _ => normalizedTest (I:=I) b h) r := by
  intro τ ht
  have hcap : ∀ s : Face 3, ∀ x ∈ I.sites, ‖normalizedTest (I:=I) b h x * τ s x‖ ≤ 1 :=
    fun s x hx => twisted_cap hh (ht s) x hx
  have hsc := score_cube (fun _ => normalizedTest (I:=I) b h) τ hcap
  have hI : (0:ℝ) < I.sites.card := by exact_mod_cast I.card_pos
  have hlev : 1 ≤ level b := one_le_exp (by positivity)
  have hκ : cubeSum (lift I (fun x => normalizedTest (I:=I) b h x * τ univ x)) /
      (Fintype.card (DG.Padded I) : ℝ)^4 ≤ 2 * exp (-(c^40)/16) := by
    by_contra hcon
    rw [not_le] at hcon
    have hk : exp (-(c^40)) ≤
        (cubeSum (lift I (fun x => normalizedTest (I:=I) b h x * τ univ x)) /
          (Fintype.card (DG.Padded I) : ℝ)^4 / 2)^16 := by
      have h1 : exp (-(c^40)/16) ≤
          cubeSum (lift I (fun x => normalizedTest (I:=I) b h x * τ univ x)) /
            (Fintype.card (DG.Padded I) : ℝ)^4 / 2 := by
        linarith only [hcon]
      have e : exp (-(c^40)) = (exp (-(c^40)/16))^16 := by
        rw [← exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [e]
      exact pow_le_pow_left₀ (exp_pos _).le h1 16
    obtain ⟨Lm,m,F,g,hL,hF,hcor⟩ := lift_inverse I hc hn hi (hcap univ) hk
    have hτ' : Twist A (β^60) (fun x => ((Lm (τ univ x) : ℝ) : ℂ)) := by
      rcases hL with rfl | rfl
      · exact twist_re (ht univ)
      · exact twist_im (pow_nonneg hβ 60) (ht univ)
    have hlin : ∀ x, Lm (normalizedTest (I:=I) b h x * τ univ x) =
        h x / level b * Lm (τ univ x) := by
      intro x
      rw [normalizedTest,← Complex.real_smul,map_smul,smul_eq_mul]
    have hqu : ‖cavg I.sites (fun x => ((Lm (τ univ x) : ℝ) : ℂ) *
        ((g.test F x : ℝ) : ℂ) * (h x : ℂ))‖ ≤ θ :=
      hq (fun x => ((Lm (τ univ x) : ℝ) : ℂ) * ((g.test F x : ℝ) : ℂ))
        ⟨fun x => ((Lm (τ univ x) : ℝ) : ℂ),m,F,g,hτ',hF,fun _ => rfl⟩
    obtain ⟨tot,htot⟩ : ∃ tot : ℝ, tot = ∑ x ∈ I.sites,
        Lm (normalizedTest (I:=I) b h x * τ univ x) * g.test F x := ⟨_,rfl⟩
    rw [← htot] at hcor
    have hsumR : ∑ x ∈ I.sites, Lm (τ univ x) * g.test F x * h x = level b * tot := by
      rw [htot,mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [hlin x]
      calc Lm (τ univ x) * g.test F x * h x
          = h x * Lm (τ univ x) * g.test F x := by ring
        _ = level b * (h x / level b) * Lm (τ univ x) * g.test F x := by
            rw [mul_div_cancel₀ _ (level_pos b).ne']
        _ = level b * (h x / level b * Lm (τ univ x) * g.test F x) := by ring
    have hnorm : ‖cavg I.sites (fun x => ((Lm (τ univ x) : ℝ) : ℂ) *
        ((g.test F x : ℝ) : ℂ) * (h x : ℂ))‖ = level b * |tot| / (I.sites.card : ℝ) := by
      have e : (fun x => ((Lm (τ univ x) : ℝ) : ℂ) * ((g.test F x : ℝ) : ℂ) * (h x : ℂ)) =
          fun x => ((Lm (τ univ x) * g.test F x * h x : ℝ) : ℂ) := by
        funext x
        rw [Complex.ofReal_mul,Complex.ofReal_mul]
      rw [e,cavg,← Complex.ofReal_sum,← Complex.ofReal_div,Complex.norm_real,
        Real.norm_eq_abs,hsumR,abs_div,abs_mul,abs_of_pos (level_pos b),abs_of_pos hI]
    have hS1 : level b * |tot| ≤ θ * (I.sites.card : ℝ) := by
      rw [← div_le_iff₀ hI,← hnorm]
      exact hqu
    have h2 : exp (-(c^172)) * ((4:ℝ)^I.n * (I.sites.card : ℝ)) ≤ |tot| := by
      rw [← padded_size I]
      exact hcor
    have h3 : (4:ℝ)^I.n * exp (-(c^172)) * (I.sites.card : ℝ) ≤ θ * (I.sites.card : ℝ) := by
      calc (4:ℝ)^I.n * exp (-(c^172)) * (I.sites.card : ℝ)
          = exp (-(c^172)) * ((4:ℝ)^I.n * (I.sites.card : ℝ)) := by ring
        _ ≤ |tot| := h2
        _ ≤ level b * |tot| := le_mul_of_one_le_left (abs_nonneg _) hlev
        _ ≤ θ * (I.sites.card : ℝ) := hS1
    exact absurd (le_of_mul_le_mul_right h3 hI) (not_le.mpr hθ)
  have h16 : ‖spatialScore I (fun _ => normalizedTest (I:=I) b h) τ‖^16 ≤ r^16 :=
    hsc.trans ((mul_le_mul_of_nonneg_left hκ (by positivity)).trans hρ)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr (by norm_num)).mp h16

variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total}

/-- The slice estimate at order three for a function that is quiet against
the twists times the tests with one central coordinate: the dominating
function has small mean under the sampling rule. All sizes are left free,
subject to the two numerical conditions. -/
theorem cubic_slice_quiet {β L ε ε₀ r c θ : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε₀ : 0 < ε₀)
    (hcmp : H.Comparison call β) (hv : DI.Slice β A.box V)
    (hc : (10:ℝ)^600 ≤ c) (hn : 0 < I.n) (hi : (I.n:ℝ) ≤ c) (hβ : 0 ≤ β)
    (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (TwistTest A (β^60) (4*c^185)) θ h)
    (hθ : θ < (4:ℝ)^I.n * exp (-(c^172))) (hr : 0 ≤ r)
    (hρ : ((4:ℝ)^I.n)^128 * (2 * exp (-(c^40)/16)) ≤ r^16)
    (hκ : ((4:ℝ)^A.total)^4 * (exp (-β) + exp (β^60) * r) ≤ ((ε₀^2)^2)^2) :
    (H.law call).apply (cubicSmoothed b L ε V h) ≤ level b * (L * ε₀ + ε) :=
  cubic_slice H call hL hε hε₀ hcmp hv hh (cubic_tests hc hn hi hβ hh hq hθ hr hρ) hκ

end DX
end FourTerm
