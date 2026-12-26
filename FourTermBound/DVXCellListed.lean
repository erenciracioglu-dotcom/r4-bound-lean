module

public import FourTermBound.DVXListed
public import FourTermBound.DVXCell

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

section general
variable {G : Type} [AddCommGroup G] [Fintype G]

/-- A fixed list from an inverse statement. Let the real functions
`read i`, bounded by one, satisfy: every function bounded by one whose
cube exceeds `κ` correlates at level `δ` with one of them. Then for two
functions `W`, `I` bounded by one and a threshold `σ` there is a list of
at most `n` indices (`n * δ^2 > 1`) such that, outside a share
`sqrt κ * (16/σ^2)^4` of the translations `h`, every character whose
Fourier coefficient of `W * I(. + h)` exceeds `σ` has a Fourier
coefficient of size `σ/(2 n^2)` for one listed function times
`I(. + h)`. -/
theorem listed_of_inverse (C₀ : Pairing G) {ι : Type} (read : ι → G → ℝ)
    (hcap : ∀ i y, |read i y| ≤ 1) {δ κ σ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hinv : ∀ g : G → ℝ, (∀ y, |g y| ≤ 1) → ¬ C₀.cube (fun y => (g y:ℂ)) ≤ κ →
      ∃ i, δ ≤ |avg univ (fun y => g y * read i y)|)
    (hn : 1 < (n:ℝ) * δ^2) {W I : G → ℝ} (hw : ∀ y, |W y| ≤ 1) (hI : ∀ y, |I y| ≤ 1)
    (h0 : 0 < σ) (h1 : σ ≤ 1) :
    ∃ Y : Finset ι, Y.card ≤ n ∧
      Most (sqrt κ * (16/σ^2)^4)
        (fun h => ∀ ξ, σ < ‖C₀.coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ‖ →
          ∃ i ∈ Y, σ/(2*(n:ℝ)^2) ≤
            ‖C₀.coeff (fun x => (read i x:ℂ) * (I (x+h):ℂ)) ξ‖) := by
  have hR : 0 < 4/σ := div_pos four_pos h0
  have hR1 : 1 ≤ 4/σ := (one_le_div h0).mpr (by linarith only [h1])
  have hθ : 0 < σ^2/16 := div_pos (pow_pos h0 2) (by norm_num)
  have e1 : (4/σ)*(σ^2/16) = σ/4 := by
    rw [div_mul_div_comm,div_eq_div_iff (mul_ne_zero h0.ne' (by norm_num)) (by norm_num)]
    ring
  have e2 : 1/(4/σ) = σ/4 := one_div_div 4 σ
  have hs : (4/σ)*(σ^2/16) + 1/(4/σ) ≤ σ/2 := by
    rw [e1,e2]
    exact le_of_eq (by ring)
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · rw [h,Nat.cast_zero,zero_mul] at hn
      exact absurd hn (by norm_num)
    · exact h
  have he := Huber.initial (s := (univ : Finset G)) univ_nonempty hR.le (fun i _ => hw i)
  obtain ⟨Y,w,hy,hu,ho,hf⟩ := Huber.learn univ univ_nonempty read (fun _ => True)
    (fun g => C₀.cube (fun y => (g y:ℂ)) ≤ κ) hR1 hδ hδ1 (fun i _ x _ => hcap i x)
    (fun g hg h₀ => by
      obtain ⟨i,hi⟩ := hinv g hg h₀
      exact ⟨i,trivial,hi⟩)
    (he.trans_lt hn)
  refine ⟨Y,hy,?_⟩
  have key := most_listed C₀ W I
    (Huber.normalized (4/σ) (Huber.residual W Y w read))
    (fun y => Huber.residual W Y w read y -
      4/σ * Huber.normalized (4/σ) (Huber.residual W Y w read) y)
    Y w read hR hθ hnpos hI hy (fun i hi => (hu i hi).2)
    (fun x => by
      show W x = (∑ i ∈ Y, w i * read i x) +
        (4/σ * _ + ((W x - ∑ i ∈ Y, w i * read i x) - 4/σ * _))
      ring)
    (Huber.mean_tail hR (hf.trans he)) hs
  have c1 : sqrt (C₀.cube (fun y => ((Huber.normalized (4/σ)
      (Huber.residual W Y w read) y:ℝ):ℂ))) ≤ sqrt κ := Real.sqrt_le_sqrt ho
  have c2 : sqrt (C₀.cube (fun y => (I y:ℂ))) ≤ 1 :=
    Real.sqrt_le_one.mpr (cube_le_one _ fun x => by
      rw [Complex.norm_real,Real.norm_eq_abs]
      exact hI x)
  have e4 : (16/σ^2)^4 = ((σ^2/16)^4)⁻¹ := by rw [← inv_pow,inv_div]
  apply le_trans key
  rw [e4,← div_eq_mul_inv]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (mul_le_mul c1 c2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

end general

variable {J : Box} {b σ : ℝ} {W I : Residue J → ℝ}

/-- Number of cells in the fixed list. -/
def cellSteps (b : ℝ) : ℕ := ⌈exp (2*cellGap b)⌉₊ + 1

lemma cellSteps_pos (b : ℝ) : 0 < cellSteps b := by
  unfold cellSteps
  exact Nat.succ_pos _

lemma cell_steps (b : ℝ) : 1 < (cellSteps b:ℝ) * exp (-(cellGap b))^2 := by
  have h1 : exp (2*cellGap b) < (cellSteps b:ℝ) := by
    unfold cellSteps
    push_cast
    linarith only [Nat.le_ceil (exp (2*cellGap b))]
  have h2 : exp (-(cellGap b))^2 = (exp (2*cellGap b))⁻¹ := by
    rw [← exp_nat_mul,← exp_neg]
    congr 1
    push_cast
    ring
  rw [h2,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _),one_mul]
  exact h1

/-- The fixed list of cells for the significant characters. For two
functions bounded by one on the cyclic group and a threshold `σ`, there is
a list of at most `cellSteps b` cells such that, outside a share
`exp(-(b^40)/2) * (16/σ^2)^4` of the translations `h`, every character
whose Fourier coefficient of `W * I(. + h)` exceeds `σ` has a Fourier
coefficient of size `σ/(2*cellSteps b^2)` for one listed cell times
`I(. + h)`. -/
theorem cell_listed (hD : (10:ℝ)^600 ≤ b) (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b)
    (hw : ∀ y, |W y| ≤ 1) (hI : ∀ y, |I y| ≤ 1) (h0 : 0 < σ) (h1 : σ ≤ 1) :
    ∃ Y : Finset (Cell J b), Y.card ≤ cellSteps b ∧
      Most (exp (-(b^40)/2) * (16/σ^2)^4)
        (fun h => ∀ ξ, σ < ‖(dual J).coeff (fun x => (W x:ℂ) * (I (x+h):ℂ)) ξ‖ →
          ∃ A ∈ Y, σ/(2*(cellSteps b:ℝ)^2) ≤
            ‖(dual J).coeff (fun x => (A.read x:ℂ) * (I (x+h):ℂ)) ξ‖) := by
  have key := listed_of_inverse (dual J) (fun A : Cell J b => A.read)
    (fun A y => A.read_cap y) (exp_pos (-(cellGap b))).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (cellGap_nonneg hD)))
    (fun g hg h₀ => cell_inverse hD hn hi hg (le_of_lt (lt_of_not_ge h₀)))
    (cell_steps b) hw hI h0 h1
  rw [Real.exp_half]
  exact key

end DX
end FourTerm
