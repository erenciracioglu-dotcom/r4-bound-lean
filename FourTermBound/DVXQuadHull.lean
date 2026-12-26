module

public import FourTermBound.DVXQuadPhase

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
open scoped ComplexConjugate
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open DG Cubes Cubes.Count

variable {m : ℕ}

lemma eighth_root {x y : ℝ} (hx : 0 ≤ x) (h : x^8 ≤ y) :
    x ≤ Real.sqrt (Real.sqrt (Real.sqrt y)) := by
  have e4 : (x^4)^2 = x^8 := by ring
  have e2 : (x^2)^2 = x^4 := by ring
  have h4 : x^4 ≤ Real.sqrt y := by
    rw [← Real.sqrt_sq (pow_nonneg hx 4)]
    exact Real.sqrt_le_sqrt (e4.trans_le h)
  have h2 : x^2 ≤ Real.sqrt (Real.sqrt y) := by
    rw [← Real.sqrt_sq (sq_nonneg x)]
    exact Real.sqrt_le_sqrt (e2.trans_le h4)
  rw [← Real.sqrt_sq hx]
  exact Real.sqrt_le_sqrt h2

lemma octMean_nonneg (V : Progressions m) (F : Pt m → ℝ) : 0 ≤ octMean V F := by
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ) < ((4:ℝ)^m)^4)
  rw [mul_zero]
  exact (pow_nonneg (norm_nonneg _) 8).trans (slice_eighth V F (Quadratic.const 0))

/-- The bound for the mean of a real function against any quadratic phase on
a product of progressions: the eighth root of `(4^m)^4` times its 3-cube
average. -/
def octRoot (V : Progressions m) (F : Pt m → ℝ) : ℝ :=
  Real.sqrt (Real.sqrt (Real.sqrt (((4:ℝ)^m)^4 * octMean V F)))

lemma slice_root (V : Progressions m) (F : Pt m → ℝ) {Q : Pt m → ℝ} (hQ : Quadratic Q) :
    ‖cavg V.support (fun v => (F v : ℂ) * wave (Q v))‖ ≤ octRoot V F :=
  eighth_root (norm_nonneg _) (slice_eighth V F hQ)

/-- A function that is uniformly within `ε` of a combination of quadratic
phases with total coefficient weight at most `L`. -/
def QuadHull (m : ℕ) (L ε : ℝ) (A : Pt m → ℂ) : Prop :=
  ∃ (N : ℕ) (c : Fin N → ℂ) (Q : Fin N → Pt m → ℝ),
    (∑ k, ‖c k‖) ≤ L ∧ (∀ k, Quadratic (Q k)) ∧
      ∀ t, ‖A t - ∑ k, c k * wave (Q k t)‖ ≤ ε

lemma cavg_sum {α ι : Type} (s : Finset α) (t : Finset ι) (c : ι → ℂ) (T : ι → α → ℂ) :
    cavg s (fun v => ∑ k ∈ t, c k * T k v) = ∑ k ∈ t, c k * cavg s (T k) := by
  simp only [cavg,div_eq_mul_inv]
  rw [sum_comm,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  rw [← mul_sum,mul_assoc]

/-- The mean of a bounded real function against a function in the hull of
the quadratic phases is controlled by the 3-cube average of the function. -/
theorem hull_slice (V : Progressions m) (F : Pt m → ℝ) {M L ε : ℝ} {A : Pt m → ℂ}
    (hF : ∀ v ∈ V.support, |F v| ≤ M) (hA : QuadHull m L ε A) :
    ‖cavg V.support (fun v => (F v : ℂ) * A v)‖ ≤ L * octRoot V F + M * ε := by
  obtain ⟨N,c,Q,hc,hQ,hε⟩ := hA
  have hr : 0 ≤ octRoot V F := Real.sqrt_nonneg _
  have he : ∀ v, (F v : ℂ) * A v =
      (∑ k, c k * ((F v : ℂ) * wave (Q k v))) +
        (F v : ℂ) * (A v - ∑ k, c k * wave (Q k v)) := by
    intro v
    have e1 : ∑ k, c k * ((F v : ℂ) * wave (Q k v)) =
        (F v : ℂ) * ∑ k, c k * wave (Q k v) := by
      rw [mul_sum]
      exact sum_congr rfl fun k _ => by ring
    rw [e1]
    ring
  have hs : cavg V.support (fun v => ∑ k, c k * ((F v : ℂ) * wave (Q k v))) =
      ∑ k, c k * cavg V.support (fun v => (F v : ℂ) * wave (Q k v)) :=
    cavg_sum V.support univ c (fun k v => (F v : ℂ) * wave (Q k v))
  rw [cavg.congr (fun v _ => he v),cavg.add,hs]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · calc ‖∑ k, c k * cavg V.support (fun v => (F v : ℂ) * wave (Q k v))‖
        ≤ ∑ k, ‖c k * cavg V.support (fun v => (F v : ℂ) * wave (Q k v))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k, ‖c k‖ * octRoot V F := sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (slice_root V F (hQ k)) (norm_nonneg _)
      _ = (∑ k, ‖c k‖) * octRoot V F := (sum_mul _ _ _).symm
      _ ≤ L * octRoot V F := mul_le_mul_of_nonneg_right hc hr
  · refine cavg.norm_le V.present fun v hv => ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (hF v hv) (hε v) (norm_nonneg _) ((abs_nonneg _).trans (hF v hv))

end DX
end FourTerm
