module

public import FourTermBound.DVXShiftMost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DX
open DG DG.Pairing DC
variable {G : Type} [AddCommGroup G] [Fintype G]

lemma coeff_add (C₀ : Pairing G) (f g : G → ℂ) (ξ : G) :
    C₀.coeff (fun x => f x + g x) ξ = C₀.coeff f ξ + C₀.coeff g ξ := by
  unfold coeff
  rw [← cavg.add]
  exact cavg.congr fun x _ => add_mul _ _ _

lemma coeff_smul (C₀ : Pairing G) (z : ℂ) (f : G → ℂ) (ξ : G) :
    C₀.coeff (fun x => z * f x) ξ = z * C₀.coeff f ξ := by
  unfold coeff
  rw [← cavg.mul]
  exact cavg.congr fun x _ => mul_assoc _ _ _

lemma coeff_sum (C₀ : Pairing G) {ι : Type} (Y : Finset ι) (f : ι → G → ℂ) (ξ : G) :
    C₀.coeff (fun x => ∑ i ∈ Y, f i x) ξ = ∑ i ∈ Y, C₀.coeff (f i) ξ := by
  unfold coeff
  exact (cavg.congr fun x _ => sum_mul _ _ _).trans
    (interchange Y univ (fun i x => f i x * conj (C₀.χ ξ x)))

lemma coeff_norm (C₀ : Pairing G) (f : G → ℂ) (ξ : G) :
    ‖C₀.coeff f ξ‖ ≤ avg univ (fun x => ‖f x‖) := by
  unfold coeff
  apply (cavg.norm_le_avg _ _).trans_eq
  exact avg.congr fun x _ => by rw [norm_mul,Complex.norm_conj,C₀.norm,mul_one]

/-- The cube of a function bounded by one is at most one. -/
lemma cube_le_one (C₀ : Pairing G) {f : G → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) : C₀.cube f ≤ 1 := by
  rw [cube_free]
  apply avg.bound univ_nonempty
  intro h _
  unfold power
  apply avg.bound univ_nonempty
  intro a _
  have hd (x : G) : ‖diff f h x‖ ≤ 1 := by
    unfold diff
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hf _) (hf _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hc : ‖corr (diff f h) (diff f h) a‖ ≤ 1 := by
    unfold corr
    apply cavg.norm_le univ_nonempty
    intro x _
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hd _) (hd _) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)
  exact pow_le_one₀ (norm_nonneg _) hc

/-- From a decomposition `W = sum of listed parts + R * N + E` with `N` of
small cube and `E` small in mean: for most translations `h`, every large
Fourier coefficient of `W * I(. + h)` comes with a large Fourier
coefficient of one listed part times `I(. + h)`. -/
theorem most_listed (C₀ : Pairing G) {ι : Type} (W I N E : G → ℝ) (Y : Finset ι)
    (w : ι → ℝ) (v : ι → G → ℝ) {R θ σ : ℝ} {n : ℕ} (hR : 0 < R) (hθ : 0 < θ)
    (hn : 0 < n) (hI : ∀ x, |I x| ≤ 1) (hy : Y.card ≤ n) (hw : ∀ i ∈ Y, |w i| ≤ (n:ℝ))
    (hd : ∀ x, W x = (∑ i ∈ Y, w i * v i x) + (R * N x + E x))
    (hE : avg univ (fun y => |E y|) ≤ 1/R) (hs : R*θ + 1/R ≤ σ/2) :
    Most (sqrt (C₀.cube (fun y => (N y:ℂ))) * sqrt (C₀.cube (fun y => (I y:ℂ))) / θ^4)
      (fun h => ∀ ξ, σ < ‖C₀.coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ‖ →
        ∃ i ∈ Y, σ/(2*(n:ℝ)^2) ≤ ‖C₀.coeff (fun x => (v i x:ℂ) * (I (x+h):ℂ)) ξ‖) := by
  apply (shift_most C₀ (fun y => (N y:ℂ)) (fun y => (I y:ℂ)) hθ).weaken
  intro h hh ξ hξ
  by_contra hc
  push Not at hc
  have hσ : 0 ≤ σ := by linarith only [hs,mul_pos hR hθ,one_div_pos.mpr hR]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have hne : (n:ℝ) ≠ 0 := hn'.ne'
  have hfun : (fun x => (W x:ℂ) * (I (x+h):ℂ)) = fun x =>
      (∑ i ∈ Y, (w i:ℂ) * ((v i x:ℂ) * (I (x+h):ℂ))) +
        ((R:ℂ) * ((N x:ℂ) * (I (x+h):ℂ)) + (E x:ℂ) * (I (x+h):ℂ)) := by
    funext x
    have e3 : (W x:ℂ) = (∑ i ∈ Y, (w i:ℂ) * (v i x:ℂ)) + ((R:ℂ) * (N x:ℂ) + (E x:ℂ)) := by
      have ht := congrArg (fun r : ℝ => (r:ℂ)) (hd x)
      push_cast at ht
      exact ht
    rw [e3,add_mul,add_mul,sum_mul]
    simp only [mul_assoc]
  have hco : C₀.coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ =
      (∑ i ∈ Y, (w i:ℂ) * C₀.coeff (fun x => (v i x:ℂ) * (I (x+h):ℂ)) ξ) +
        ((R:ℂ) * C₀.coeff (fun x => (N x:ℂ) * (I (x+h):ℂ)) ξ +
          C₀.coeff (fun x => (E x:ℂ) * (I (x+h):ℂ)) ξ) := by
    rw [hfun,coeff_add,coeff_add,coeff_sum,coeff_smul]
    simp only [coeff_smul]
  have h1 : ‖∑ i ∈ Y, (w i:ℂ) * C₀.coeff (fun x => (v i x:ℂ) * (I (x+h):ℂ)) ξ‖ ≤ σ/2 := by
    apply (norm_sum_le _ _).trans
    have hb : ∀ i ∈ Y, ‖(w i:ℂ) * C₀.coeff (fun x => (v i x:ℂ) * (I (x+h):ℂ)) ξ‖ ≤
        (n:ℝ) * (σ/(2*(n:ℝ)^2)) := by
      intro i hi
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul (hw i hi) (hc i hi).le (norm_nonneg _) (Nat.cast_nonneg _)
    apply (sum_le_sum hb).trans
    rw [sum_const,nsmul_eq_mul]
    have e : (n:ℝ) * ((n:ℝ) * (σ/(2*(n:ℝ)^2))) = σ/2 := by
      rw [← mul_assoc,← mul_div_assoc,
        div_eq_div_iff (mul_ne_zero two_ne_zero (pow_ne_zero 2 hne)) two_ne_zero]
      ring
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hy)
      (mul_nonneg hn'.le (div_nonneg hσ (by positivity)))).trans_eq e
  have h2 : ‖(R:ℂ) * C₀.coeff (fun x => (N x:ℂ) * (I (x+h):ℂ)) ξ‖ ≤ R*θ := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left (hh ξ) hR.le
  have h3 : ‖C₀.coeff (fun x => (E x:ℂ) * (I (x+h):ℂ)) ξ‖ ≤ 1/R := by
    apply (coeff_norm C₀ _ ξ).trans
    refine le_trans (avg.mono fun x _ => ?_) hE
    show ‖(E x:ℂ) * (I (x+h):ℂ)‖ ≤ |E x|
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (hI _)
  have hfin : ‖C₀.coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ‖ ≤ σ := by
    rw [hco]
    apply (norm_add_le _ _).trans
    apply (add_le_add h1 ((norm_add_le _ _).trans (add_le_add h2 h3))).trans
    linarith only [hs]
  exact (not_lt.mpr hfin) hξ

end DX
end FourTerm
