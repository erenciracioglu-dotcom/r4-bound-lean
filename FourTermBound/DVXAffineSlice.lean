module

public import FourTermBound.DVXSliceFourth
public import FourTermBound.DVXAffineTests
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

namespace DX
open DN DN.LiftLaw DP DT Cubes Cubes.Count
open scoped ComplexConjugate

section general
variable {m n : ℕ} {b : ℝ}

/-- The parallelogram average of a real function on a product of progressions. -/
def quadMean (V : Progressions m) (F : Pt m → ℝ) : ℝ :=
  avg (quads V.support) (fun t => F t.1 * F t.2.1 * F t.2.2 * F (t.2.1 + t.2.2 - t.1))

lemma quadMean_cube (V : Progressions m) (F : Pt m → ℝ) :
    cavg (cubes 2 V) (fun X => ∏ s : Face 2, (F (point (rows X) s) : ℂ)) =
      ((quadMean V F : ℝ) : ℂ) := by
  rw [quadMean,← cavg.cast]
  refine (square_avg V (fun _ x => (F x : ℂ))).trans (cavg.congr fun t _ => ?_)
  simp only [Complex.ofReal_mul]

lemma quadMean_nonneg (V : Progressions m) (F : Pt m → ℝ) : 0 ≤ quadMean V F := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < 4^m)
  rw [mul_zero]
  exact (pow_nonneg (norm_nonneg _) 4).trans (slice_fourth V F (Phase.one m))

lemma fourth_root {x y : ℝ} (hx : 0 ≤ x) (h : x^4 ≤ y) : x ≤ Real.sqrt (Real.sqrt y) := by
  have e : (x^2)^2 = x^4 := by ring
  have h2 : x^2 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (sq_nonneg x)]
    exact Real.sqrt_le_sqrt (e.trans_le h)
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt h2

/-- Two uses of the first moment bound: the mean of a fourth root. -/
lemma root_moment {α : Type} (Q : Rule α) {x : α → ℝ} {ε : ℝ} (he : 0 < ε)
    (hx : ∀ i, 0 ≤ x i) (h : Q.apply x ≤ (ε^2)^2) :
    Q.apply (fun i => Real.sqrt (Real.sqrt (x i))) ≤ ε := by
  have h1 : Q.apply (fun i => |Real.sqrt (x i)|) ≤ ε^2 :=
    first_moment (Q:=Q) (by positivity)
      ((Q.congr (fun i _ => Real.sq_sqrt (hx i))).trans_le h)
  have h2 : Q.apply (fun i => |Real.sqrt (Real.sqrt (x i))|) ≤ ε :=
    first_moment (Q:=Q) he
      ((Q.congr (fun i _ => (Real.sq_sqrt (Real.sqrt_nonneg (x i))).trans
        (abs_of_nonneg (Real.sqrt_nonneg (x i))).symm)).trans_le h1)
  exact (Q.congr (fun i _ =>
    (abs_of_nonneg (Real.sqrt_nonneg (Real.sqrt (x i)))).symm)).trans_le h2

/-- The bill of the affine slice estimate. -/
lemma affine_bill (hb : 100 ≤ b) (hm : (m:ℝ) ≤ b) (hn : (n:ℝ) ≤ b) :
    (4:ℝ)^m * (exp (-(b^32)) + exp ((b^32)^60) * (2^n * (rate b * rate b))) ≤
      (exp (-(b^30))^2)^2 := by
  have h2n : (2:ℝ)^n ≤ exp b := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    calc (2:ℝ)^n ≤ (exp 1)^n := pow_le_pow_left₀ (by norm_num) h2 n
      _ = exp n := by rw [← exp_nat_mul,mul_one]
      _ ≤ exp b := exp_monotone hn
  have hrate : (2:ℝ)^n * rate b ≤ 1 := by
    calc (2:ℝ)^n * rate b ≤ exp b * rate b := mul_le_mul_of_nonneg_right h2n (rate_pos b).le
      _ = exp (b^1) * exp (-(b^9000)) := by rw [pow_one,rate]
      _ ≤ exp (-(b^0)) := pay hb (by decide) (by decide)
      _ ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have h3 : (2:ℝ)^n * (rate b * rate b) ≤ rate b := by
    calc (2:ℝ)^n * (rate b * rate b) = ((2:ℝ)^n * rate b) * rate b := by ring
      _ ≤ 1 * rate b := mul_le_mul_of_nonneg_right hrate (rate_pos b).le
      _ = rate b := one_mul _
  have hc : exp ((b^32)^60) * (2^n * (rate b * rate b)) ≤ exp (-(b^32)) := by
    apply (mul_le_mul_of_nonneg_left h3 (exp_pos _).le).trans
    rw [← pow_mul,rate]
    exact pay hb (by decide) (by decide)
  have hX : exp (-(b^32)) + exp ((b^32)^60) * (2^n * (rate b * rate b)) ≤ exp (-(b^31)) :=
    (add_le_add le_rfl hc).trans (sum_errors hb (by decide : 31 < 32) (by decide : 31 < 32))
  have hX0 : 0 ≤ exp (-(b^32)) + exp ((b^32)^60) * (2^n * (rate b * rate b)) :=
    add_nonneg (exp_pos _).le (mul_nonneg (exp_pos _).le
      (mul_nonneg (by positivity) (mul_nonneg (rate_pos b).le (rate_pos b).le)))
  have h4 : (4:ℝ)^m ≤ exp (3*b) := by
    have h4' : (4:ℝ) ≤ exp 3 := by linarith only [add_one_le_exp (3:ℝ)]
    calc (4:ℝ)^m ≤ (exp 3)^m := pow_le_pow_left₀ (by norm_num) h4' m
      _ = exp (m * 3) := by rw [← exp_nat_mul]
      _ ≤ exp (3*b) := exp_monotone (by linarith only [hm])
  have e : (exp (-(b^30))^2)^2 = exp (-(4*b^30)) := by
    rw [← exp_nat_mul,← exp_nat_mul]
    congr 1
    push_cast
    ring
  have e31 : b^31 = b * b^30 := by ring
  have hp : 100 * b^30 ≤ b^31 := by
    rw [e31]
    exact mul_le_mul_of_nonneg_right hb (by positivity)
  have hb30 : b ≤ b^30 := le_self_pow₀ (by linarith only [hb]) (by decide)
  calc (4:ℝ)^m * (exp (-(b^32)) + exp ((b^32)^60) * (2^n * (rate b * rate b)))
      ≤ exp (3*b) * exp (-(b^31)) := mul_le_mul h4 hX hX0 (exp_pos _).le
    _ ≤ (exp (-(b^30))^2)^2 := by
        rw [e,← exp_add,exp_le_exp]
        linarith only [hp,hb30,hb]

end general

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {h : Pt I.n → ℝ}

/-- The lifted tests of the affine models: a site function read through the
spatial draw, times an exponential phase in the lifted variables. -/
def wavy (h : Pt I.n → ℝ) (Q : Drawn A) (χ : Pt A.total → ℂ) (z : Pt A.total) : ℂ :=
  ↑(h (Q.R.site z)) * χ z

/-- The dominating function of the affine slice estimate. -/
def affineSmoothed (b : ℝ) (V : Progressions A.total) (h : Pt I.n → ℝ) (R : Drawn A) : ℝ :=
  level b * Real.sqrt (Real.sqrt
    ((4:ℝ)^A.total * quadMean V (fun z => h (R.R.site z) / level b)))

/-- One function dominates the slice means against all exponential phases. -/
theorem affine_controls (b : ℝ) (V : Progressions A.total) (h : Pt I.n → ℝ) :
    Controls (I:=A.box) (H.law call) (Phase A.total) (wavy h) V (affineSmoothed b V h) := by
  refine fun R _ => ⟨mul_nonneg (level_pos b).le (Real.sqrt_nonneg _),fun χ hχ => ?_⟩
  change ‖cavg V.support (fun z => (h (R.R.site z):ℂ) * χ z)‖ ≤ _
  have hL : ((level b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (level_pos b).ne'
  have he (z : Pt A.total) : (h (R.R.site z):ℂ) * χ z =
      ((level b : ℝ) : ℂ) * (((h (R.R.site z) / level b : ℝ) : ℂ) * χ z) := by
    rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hL]
  rw [cavg.congr (fun z _ => he z),cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (level_pos b)]
  exact mul_le_mul_of_nonneg_left
    (fourth_root (norm_nonneg _) (slice_fourth V (fun z => h (R.R.site z) / level b) hχ))
    (level_pos b).le

/-- The order two score of a normalized test is the rule mean of the
parallelogram averages on the slice. -/
lemma affine_sample (V : Progressions A.total) (h : Pt I.n → ℝ) :
    (H.score (j:=2) call V (fun _ => normalizedTest (I:=I) b h)).re =
      (H.law call).apply (fun R => quadMean V (fun z => h (R.R.site z) / level b)) := by
  rw [LiftLaw.score,Rule.re]
  refine Rule.congr _ fun R _ => ?_
  exact (congrArg Complex.re (quadMean_cube V (fun z => h (R.R.site z) / level b))).trans
    (Complex.ofReal_re _)

/-- DP at `j = 2`, on one slice: for the quiet part of an affine model the
dominating function has small mean under the sampling rule. -/
theorem affine_slice (hb : B p ≤ b) (hc : H.Comparison call (b^32))
    (hv : DI.Slice (b^32) A.box V) (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (TwistPhase A ((b^32)^60)) (rate b) h) :
    (H.law call).apply (affineSmoothed b V h) ≤ exp (-(b^29)) := by
  have hb' : 100 ≤ b := A.big.trans hb
  have hm : (A.total : ℝ) ≤ b := (A.parameters.dim call).trans hb
  have hn : (I.n : ℝ) ≤ b := by
    have h1 : I.n ≤ A.total := by
      show I.n ≤ I.n + 32 + DS.rest p A.a + A.actual
      omega
    exact (Nat.cast_le.mpr h1).trans hm
  have hx := hc 2 (by decide) V hv _ (fun _ => edge_test_cap hh) _ (square_tests hh hq)
  have he := (Complex.re_le_norm _).trans hx
  rw [affine_sample] at he
  have h4 : (H.law call).apply (fun R => (4:ℝ)^A.total *
      quadMean V (fun z => h (R.R.site z) / level b)) ≤ (exp (-(b^30))^2)^2 := by
    rw [Rule.mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (affine_bill hb' hm hn)
  have hr := root_moment (H.law call) (exp_pos (-(b^30)))
    (fun R => mul_nonneg (by positivity) (quadMean_nonneg V _)) h4
  have hu : (H.law call).apply (affineSmoothed b V h) = level b * (H.law call).apply
      (fun R => Real.sqrt (Real.sqrt
        ((4:ℝ)^A.total * quadMean V (fun z => h (R.R.site z) / level b)))) :=
    Rule.mul _ _ _
  rw [hu]
  exact (mul_le_mul_of_nonneg_left hr (level_pos b).le).trans (earn hb')

/-- DP at `j = 2`, uniformly in the slice: one function with small mean
dominates the slice means of the quiet part against every exponential phase,
on every slice. -/
theorem affine_uniform (hb : B p ≤ b) (hc : H.Comparison call (b^32))
    (hh : ∀ x, |h x| ≤ level b)
    (hq : Quiet I.sites (TwistPhase A ((b^32)^60)) (rate b) h) :
    ∃ u, (H.law call).apply u ≤ exp (-(b^4)) ∧
      ∀ V, DI.Slice b A.box V → Controls (I:=A.box) (H.law call)
        (Phase A.total) (wavy h) V u := by
  apply uniform_at_scale (A.big.trans hb) (A.parameters.dim call |>.trans hb)
  · intro R _ χ hχ z _
    change ‖(h (R.R.site z):ℂ) * χ z‖ ≤ _
    have h1 : ‖χ z‖ = 1 := hχ.unit z
    have h2 : ‖((h (R.R.site z) : ℝ) : ℂ)‖ = |h (R.R.site z)| := by
      rw [Complex.norm_real,Real.norm_eq_abs]
    rw [norm_mul,h1,mul_one,h2]
    exact hh _
  exact fun W hw => ⟨_,affine_controls H call b W h,affine_slice H call hb hc hw hh hq⟩

end DX
end FourTerm
