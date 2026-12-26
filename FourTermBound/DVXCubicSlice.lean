module

public import FourTermBound.DVXQuadHull
public import FourTermBound.DVXAffineSlice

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
variable {m : ℕ}

lemma octRoot_nonneg (V : Progressions m) (F : Pt m → ℝ) : 0 ≤ octRoot V F :=
  Real.sqrt_nonneg _

lemma octMean_cube (V : Progressions m) (F : Pt m → ℝ) :
    cavg (cubes 3 V) (fun X => ∏ s : Face 3, (F (point (rows X) s) : ℂ)) =
      ((octMean V F : ℝ) : ℂ) := by
  rw [octMean,← cavg.cast]
  refine (cube_avg V (fun _ x => (F x : ℂ))).trans (cavg.congr fun q _ => ?_)
  simp only [octReal,Complex.ofReal_mul]

/-- Three uses of the first moment bound: the mean of an eighth root. -/
lemma root_moment3 {α : Type} (Q : Rule α) {x : α → ℝ} {ε : ℝ} (he : 0 < ε)
    (hx : ∀ i, 0 ≤ x i) (h : Q.apply x ≤ ((ε^2)^2)^2) :
    Q.apply (fun i => Real.sqrt (Real.sqrt (Real.sqrt (x i)))) ≤ ε := by
  have h1 : Q.apply (fun i => |Real.sqrt (x i)|) ≤ (ε^2)^2 :=
    first_moment (Q:=Q) (by positivity)
      ((Q.congr (fun i _ => Real.sq_sqrt (hx i))).trans_le h)
  exact root_moment Q he (fun i => Real.sqrt_nonneg (x i))
    ((Q.congr (fun i _ => (abs_of_nonneg (Real.sqrt_nonneg (x i))).symm)).trans_le h1)

end general

variable {p d C : ℕ} {w t δ b : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}
variable {A : Chart p w U}
variable (H : LiftLaw A) (call : Call p C δ w t I f U)
variable {V : Progressions A.total} {h : Pt I.n → ℝ}

/-- The dominating function of the slice estimate at order three, for local
functions in the hull of the quadratic phases with weight `L` and error `ε`. -/
def cubicSmoothed (b L ε : ℝ) (V : Progressions A.total) (h : Pt I.n → ℝ) (R : Drawn A) : ℝ :=
  level b * (L * octRoot V (fun z => h (R.R.site z) / level b) + ε)

/-- One function dominates the slice means against all local functions in
the hull of the quadratic phases. -/
theorem cubic_controls (b : ℝ) {L ε : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε)
    (V : Progressions A.total) (hh : ∀ x, |h x| ≤ level b) :
    Controls (I:=A.box) (H.law call) (QuadHull A.total L ε) (wavy h) V
      (cubicSmoothed b L ε V h) := by
  refine fun R _ => ⟨mul_nonneg (level_pos b).le
    (add_nonneg (mul_nonneg hL (octRoot_nonneg V _)) hε),fun χ hχ => ?_⟩
  change ‖cavg V.support (fun z => (h (R.R.site z):ℂ) * χ z)‖ ≤ _
  have hL' : ((level b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (level_pos b).ne'
  have he (z : Pt A.total) : (h (R.R.site z):ℂ) * χ z =
      ((level b : ℝ) : ℂ) * (((h (R.R.site z) / level b : ℝ) : ℂ) * χ z) := by
    rw [Complex.ofReal_div,← mul_assoc,mul_div_cancel₀ _ hL']
  have hF : ∀ v ∈ V.support, |h (R.R.site v) / level b| ≤ 1 := by
    intro v _
    rw [abs_div,abs_of_pos (level_pos b),div_le_one (level_pos b)]
    exact hh _
  have hs := hull_slice V (fun z => h (R.R.site z) / level b) hF hχ
  rw [one_mul] at hs
  rw [cavg.congr (fun z _ => he z),cavg.mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (level_pos b)]
  exact mul_le_mul_of_nonneg_left hs (level_pos b).le

/-- The order three score of a normalized test is the rule mean of the 3-cube
averages on the slice. -/
lemma cubic_sample (V : Progressions A.total) (h : Pt I.n → ℝ) :
    (H.score (j:=3) call V (fun _ => normalizedTest (I:=I) b h)).re =
      (H.law call).apply (fun R => octMean V (fun z => h (R.R.site z) / level b)) := by
  rw [LiftLaw.score,Rule.re]
  refine Rule.congr _ fun R _ => ?_
  exact (congrArg Complex.re (octMean_cube V (fun z => h (R.R.site z) / level b))).trans
    (Complex.ofReal_re _)

/-- The slice estimate at order three, given the ambient condition of DO at
order three for the normalized function with some bound `r`: the dominating
function has small mean under the sampling rule. The comparison budget `β`
and the sizes are left free. -/
theorem cubic_slice {β L ε ε₀ r : ℝ} (hL : 0 ≤ L) (hε : 0 ≤ ε) (hε₀ : 0 < ε₀)
    (hc : H.Comparison call β) (hv : DI.Slice β A.box V)
    (hh : ∀ x, |h x| ≤ level b)
    (ht : Tests A 3 β (fun _ => normalizedTest (I:=I) b h) r)
    (hκ : ((4:ℝ)^A.total)^4 * (exp (-β) + exp (β^60) * r) ≤ ((ε₀^2)^2)^2) :
    (H.law call).apply (cubicSmoothed b L ε V h) ≤ level b * (L * ε₀ + ε) := by
  have hx := hc 3 (by decide) V hv _ (fun _ => edge_test_cap hh) _ ht
  have he := (Complex.re_le_norm _).trans hx
  rw [cubic_sample] at he
  have h4 : (H.law call).apply (fun R => ((4:ℝ)^A.total)^4 *
      octMean V (fun z => h (R.R.site z) / level b)) ≤ ((ε₀^2)^2)^2 := by
    rw [Rule.mul]
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans hκ
  have hr := root_moment3 (H.law call) hε₀
    (fun R => mul_nonneg (by positivity) (octMean_nonneg V _)) h4
  have e1 : (H.law call).apply (cubicSmoothed b L ε V h) = level b * (H.law call).apply
      (fun R => L * octRoot V (fun z => h (R.R.site z) / level b) + ε) := Rule.mul _ _ _
  have hu : (H.law call).apply (cubicSmoothed b L ε V h) = level b *
      (L * (H.law call).apply (fun R => octRoot V (fun z => h (R.R.site z) / level b)) +
        (H.law call).apply (fun _ => ε)) := by
    rw [e1,Rule.add,Rule.mul]
  have hcap : (H.law call).apply (fun _ => ε) ≤ ε := (H.law call).cap hε (fun _ _ => le_rfl)
  rw [hu]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hr hL) hcap) (level_pos b).le

end DX
end FourTerm
