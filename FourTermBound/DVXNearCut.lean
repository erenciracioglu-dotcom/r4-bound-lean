module

public import FourTermBound.DVXFlatTest
public import FourTermBound.DVAmp
public import FourTermBound.DVEvents

@[expose] public section

/-!
# Transfer of "close to an integer" between two rules that agree on waves

Written by Claude (step C4 for `SampleContacts`; the replacement for DH (5)
in section 2 of the DS note: "majorizing with a piecewise linear periodic
cutoff"). The event that a real quantity is within `tol` of an integer is
not a wave, but it lies between two values of a piecewise linear periodic
cutoff `nearCut`, and that cutoff is uniformly close to a trigonometric
polynomial with a counted number of terms (`flat_trig` of step C2). So two
finite rules whose means of every wave of the quantity differ by at most
`η` give the event nearly the same weight, at the price of doubling the
tolerance.
-/

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DX
open Grid DJ

/-- The distance to the nearest integer changes by at most the change of
the point. -/
lemma residual_lip (x y : ℝ) : |residual x| ≤ |x - y| + |residual y| := by
  have h := Pack.residual_le x (nearest y)
  have e : x - (nearest y : ℝ) = (x - y) + residual y := by
    unfold residual
    ring
  rw [e] at h
  exact h.trans (abs_add_le _ _)

/-- The distance to the nearest integer has period one. -/
lemma residual_int (x : ℝ) (z : ℤ) : |residual (x + z)| = |residual x| := by
  apply le_antisymm
  · have h := Pack.residual_le (x + z) (nearest x + z)
    have e : x + (z : ℝ) - ((nearest x + z : ℤ) : ℝ) = residual x := by
      unfold residual
      push_cast
      ring
    rw [e] at h
    exact h
  · have h := Pack.residual_le x (nearest (x + z) - z)
    have e : x - ((nearest (x + z) - z : ℤ) : ℝ) = residual (x + z) := by
      unfold residual
      push_cast
      ring
    rw [e] at h
    exact h

lemma max_zero_lip (a b : ℝ) : |max 0 a - max 0 b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  have h3 := abs_nonneg (a - b)
  rw [abs_le]
  rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
  · rw [max_eq_right ha,max_eq_right hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [max_eq_right ha,max_eq_left hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [max_eq_left ha,max_eq_right hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [max_eq_left ha,max_eq_left hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]

lemma min_one_lip (a b : ℝ) : |min 1 a - min 1 b| ≤ |a - b| := by
  have h1 := le_abs_self (a - b)
  have h2 := neg_abs_le (a - b)
  have h3 := abs_nonneg (a - b)
  rw [abs_le]
  rcases le_total a 1 with ha | ha <;> rcases le_total b 1 with hb | hb
  · rw [min_eq_right ha,min_eq_right hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [min_eq_right ha,min_eq_left hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [min_eq_left ha,min_eq_right hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]
  · rw [min_eq_left ha,min_eq_left hb]
    constructor <;> linarith only [h1,h2,h3,ha,hb]

/-- A piecewise linear cutoff with period one: equal to one where the
distance to the nearest integer is at most `tol`, and to zero where it is
more than `2*tol`. -/
def nearCut (tol t : ℝ) : ℝ := min 1 (max 0 (2 - |residual t| / tol))

lemma nearCut_range (tol t : ℝ) : 0 ≤ nearCut tol t ∧ nearCut tol t ≤ 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

lemma nearCut_one {tol t : ℝ} (ht : 0 < tol) (h : |residual t| ≤ tol) :
    nearCut tol t = 1 := by
  unfold nearCut
  apply min_eq_left
  apply le_max_of_le_right
  have h1 : |residual t| / tol ≤ 1 := (div_le_iff₀ ht).mpr (by linarith only [h])
  linarith only [h1]

lemma nearCut_off {tol t : ℝ} (ht : 0 < tol) (h : 2 * tol < |residual t|) :
    nearCut tol t = 0 := by
  unfold nearCut
  have h1 : 2 < |residual t| / tol := (lt_div_iff₀ ht).mpr h
  have h2 : max 0 (2 - |residual t| / tol) = 0 := max_eq_left (by linarith only [h1])
  rw [h2]
  exact min_eq_right zero_le_one

lemma nearCut_int (tol x : ℝ) (z : ℤ) : nearCut tol (x + z) = nearCut tol x := by
  unfold nearCut
  rw [residual_int]

lemma nearCut_lip {tol : ℝ} (ht : 0 < tol) (x y : ℝ) :
    |nearCut tol x - nearCut tol y| ≤ |x - y| / tol := by
  unfold nearCut
  apply (min_one_lip _ _).trans
  apply (max_zero_lip _ _).trans
  have e : (2 - |residual x| / tol) - (2 - |residual y| / tol) =
      (|residual y| - |residual x|) / tol := by
    ring
  rw [e,abs_div,abs_of_pos ht]
  apply div_le_div_of_nonneg_right _ ht.le
  rw [abs_le]
  have h1 := residual_lip x y
  have h2 := residual_lip y x
  rw [abs_sub_comm y x] at h2
  constructor <;> linarith only [h1,h2]

/-- The cutoff as a periodic function of one real variable with values
between -1 and 1. -/
def nearTest (tol : ℝ) : Vec 1 → ℝ := fun z => 2 * nearCut tol (z 0) - 1

/-- The cutoff is uniformly close to a trigonometric polynomial with a
counted number of terms and coefficients of modulus at most one. -/
theorem near_trig {tol bb ee : ℝ} (ht : 0 < tol) (hB : 100 ≤ bb)
    (hbt : exp (-bb) ≤ tol) (hE : bb ≤ ee) :
    ∃ (rows : Finset (Pt 1)) (c : Pt 1 → ℂ), (∀ u ∈ rows, ‖c u‖ ≤ 1) ∧
      (rows.card : ℝ) ≤ exp (14*bb*ee) ∧
      ∀ t : ℝ, |nearCut tol t - ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * t)).re| ≤
        exp (-ee) := by
  have hcap : ∀ z, |nearTest tol z| ≤ 1 := by
    intro z
    have h := nearCut_range tol (z 0)
    unfold nearTest
    rw [abs_le]
    constructor <;> linarith only [h.1,h.2]
  have hper : ∀ z (q : Pt 1), nearTest tol (z + asReal q) = nearTest tol z := by
    intro z q
    unfold nearTest
    rw [show (z + asReal q) 0 = z 0 + ((q 0 : ℤ) : ℝ) from rfl,nearCut_int]
  have hφ : ∀ z w r, 0 ≤ r → Bounded (z - w) r →
      |nearTest tol z - nearTest tol w| ≤ (2 / tol) * r := by
    intro z w r _ hzw
    have h1 := nearCut_lip ht (z 0) (w 0)
    have h2 : |z 0 - w 0| ≤ r := hzw 0
    have h3 := div_le_div_of_nonneg_right h2 ht.le
    have e : nearTest tol z - nearTest tol w =
        2 * (nearCut tol (z 0) - nearCut tol (w 0)) := by
      unfold nearTest
      ring
    have e2 : 2 / tol * r = 2 * (r / tol) := by ring
    rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),e2]
    linarith only [h1,h3]
  have hΛ : 2 / tol ≤ 2 * exp bb := by
    rw [div_le_iff₀ ht]
    have h1 : exp bb * exp (-bb) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    have h2 : exp bb * exp (-bb) ≤ exp bb * tol :=
      mul_le_mul_of_nonneg_left hbt (exp_pos _).le
    nlinarith only [h1,h2]
  have hd : ((1:ℕ):ℝ) ≤ bb := by
    rw [Nat.cast_one]
    linarith only [hB]
  obtain ⟨rows,c,hc,hcard,happ⟩ := flat_trig hcap hper hφ hB hd hΛ hE
  refine ⟨rows,c,hc,hcard,fun t => ?_⟩
  have er (u : Pt 1) : rowValue u (fun _ => t) = (u 0 : ℝ) * t := by
    simp [rowValue]
  have h := happ (fun _ => t)
  have hre := (Complex.abs_re_le_norm _).trans h
  have e3 : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  have e2 : ∀ u ∈ rows, (2 * c u * wave (rowValue u (fun _ => t))).re =
      2 * (c u * wave ((u 0 : ℝ) * t)).re := by
    intro u _
    rw [er u,mul_assoc,e3,Complex.re_ofReal_mul]
  have e : (((nearTest tol (fun _ => t) : ℝ) : ℂ) -
      (∑ u ∈ rows, 2 * c u * wave (rowValue u (fun _ => t)) - 1)).re =
      2 * (nearCut tol t - ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * t)).re) := by
    rw [Complex.sub_re,Complex.sub_re,Complex.ofReal_re,Complex.one_re,Complex.re_sum,
      sum_congr rfl e2,← mul_sum]
    unfold nearTest
    ring
  rw [e,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hre
  linarith only [hre]

/-- Two finite rules whose means of every wave of a real quantity differ by
at most `η`: the weight that the first gives to "within `tol` of an integer"
is at most the weight that the second gives to "within `2*tol` of an
integer", up to the error of the trigonometric approximation and `η` times
the number of its terms. -/
theorem near_transfer {α β : Type} (Q₁ : Rule α) (Q₂ : Rule β) (s₁ : α → ℝ)
    (s₂ : β → ℝ) {tol bb ee η : ℝ} (ht : 0 < tol) (hB : 100 ≤ bb)
    (hbt : exp (-bb) ≤ tol) (hE : bb ≤ ee)
    (hw : ∀ (m : ℤ) (c : ℂ), ‖c‖ ≤ 1 →
      |Q₁.apply (fun a => (c * wave ((m:ℝ) * s₁ a)).re) -
        Q₂.apply (fun b => (c * wave ((m:ℝ) * s₂ b)).re)| ≤ η) :
    Q₁.prob (fun a => |residual (s₁ a)| ≤ tol) ≤
      Q₂.prob (fun b => |residual (s₂ b)| ≤ 2*tol) + 2*exp (-ee) +
        exp (14*bb*ee) * η := by
  obtain ⟨rows,c,hc,hcard,happ⟩ := near_trig ht hB hbt hE
  have hη : 0 ≤ η := (abs_nonneg _).trans (hw 0 0 (by simp))
  have he : 0 ≤ exp (-ee) := (exp_pos _).le
  have h1 : Q₁.prob (fun a => |residual (s₁ a)| ≤ tol) ≤
      Q₁.apply (fun a => nearCut tol (s₁ a)) := by
    apply Q₁.mono
    intro a _
    by_cases h : |residual (s₁ a)| ≤ tol
    · simp only [h,ite_true]
      exact (nearCut_one ht h).ge
    · simp only [h,ite_false]
      exact (nearCut_range _ _).1
  have h2 : |Q₁.apply (fun a => nearCut tol (s₁ a)) -
      Q₁.apply (fun a => ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * s₁ a)).re)| ≤ exp (-ee) :=
    Q₁.close he (fun a _ => happ (s₁ a))
  have h3 : |Q₂.apply (fun b => nearCut tol (s₂ b)) -
      Q₂.apply (fun b => ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * s₂ b)).re)| ≤ exp (-ee) :=
    Q₂.close he (fun b _ => happ (s₂ b))
  have h4 : |Q₁.apply (fun a => ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * s₁ a)).re) -
      Q₂.apply (fun b => ∑ u ∈ rows, (c u * wave ((u 0 : ℝ) * s₂ b)).re)| ≤
      exp (14*bb*ee) * η := by
    have hs : ∑ u ∈ rows, |Q₁.apply (fun a => (c u * wave ((u 0 : ℝ) * s₁ a)).re) -
        Q₂.apply (fun b => (c u * wave ((u 0 : ℝ) * s₂ b)).re)| ≤ ∑ _u ∈ rows, η :=
      sum_le_sum (fun u hu => hw (u 0) (c u) (hc u hu))
    rw [sum_const,nsmul_eq_mul] at hs
    rw [Rule.apply_sum,Rule.apply_sum,← sum_sub_distrib]
    exact ((abs_sum_le_sum_abs _ _).trans hs).trans (mul_le_mul_of_nonneg_right hcard hη)
  have h5 : Q₂.apply (fun b => nearCut tol (s₂ b)) ≤
      Q₂.prob (fun b => |residual (s₂ b)| ≤ 2*tol) := by
    apply Q₂.mono
    intro b _
    by_cases h : |residual (s₂ b)| ≤ 2*tol
    · simp only [h,ite_true]
      exact (nearCut_range _ _).2
    · simp only [h,ite_false]
      exact (nearCut_off ht (not_le.mp h)).le
  have a2 := abs_le.mp h2
  have a3 := abs_le.mp h3
  have a4 := abs_le.mp h4
  linarith only [h1,a2.2,a3.1,a4.2,h5]

end DX
end FourTerm
