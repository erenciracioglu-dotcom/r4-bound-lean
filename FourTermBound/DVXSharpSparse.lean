module

public import FourTermBound.DVXSharpResidue
public import FourTermBound.DVHuberTail

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
set_option exponentiation.threshold 4096

namespace DX
open DG DC
variable {J : Box} {b R : ℝ} {W : Residue J → ℝ}

lemma sharpGap_nonneg (hD : (10:ℝ)^600 ≤ b) : 0 ≤ sharpGap b := by
  have hb : (1:ℝ) ≤ b := DA.Price.one hD
  have hb0 : (0:ℝ) ≤ b := zero_le_one.trans hb
  have ha : (1:ℝ) ≤ DA.Price.a b :=
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 10)).trans (DA.Price.wide hD)
  have hl : 0 ≤ log (DA.Price.a b) := Real.log_nonneg ha
  have hv : 0 ≤ DA.Price.level b := by
    unfold DA.Price.level
    positivity
  have h1 : 0 ≤ 10^540*(DA.Price.level b)^4*log (DA.Price.a b) :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hv 4)) hl
  have h2 : 0 ≤ 10^525*(DA.Price.level b)^3 :=
    mul_nonneg (by positivity) (pow_nonneg hv 3)
  have h3 : 0 ≤ b^123 := pow_nonneg hb0 _
  have h4 : 0 ≤ b^40 := pow_nonneg hb0 _
  have h5 : 0 ≤ b^44 := pow_nonneg hb0 _
  unfold sharpGap DG.Model.sharpLoss DG.Model.sharpRank
  linarith only [h1,h2,h3,h4,h5]

/-- Number of steps of the decomposition with sharp atoms. -/
def sharpSteps (b : ℝ) : ℕ := ⌈exp (2*sharpGap b)⌉₊ + 1

lemma sharp_steps (b : ℝ) : 1 < (sharpSteps b:ℝ) * exp (-(sharpGap b))^2 := by
  have h1 : exp (2*sharpGap b) < (sharpSteps b:ℝ) := by
    unfold sharpSteps
    push_cast
    linarith only [Nat.le_ceil (exp (2*sharpGap b))]
  have h2 : exp (-(sharpGap b))^2 = (exp (2*sharpGap b))⁻¹ := by
    rw [← exp_nat_mul,← exp_neg]
    congr 1
    push_cast
    ring
  rw [h2,← div_eq_mul_inv,lt_div_iff₀ (exp_pos _),one_mul]
  exact h1

/-- Sparse decomposition on the cyclic group with sharp atoms and a free
level. A bounded function is a combination of at most `sharpSteps b` real
and imaginary parts of progression phases of sharp rank and density, plus
the level times a bounded function of small cube, plus a part of mean at
most the inverse of the level. -/
theorem sparse_sharp (hD : (10:ℝ)^600 ≤ b) (hn : 0 < J.n) (hi : (J.n:ℝ) ≤ b)
    (hR : 1 ≤ R) (hw : ∀ y, |W y| ≤ 1) :
    ∃ (Y : Finset (SharpAtom J b)) (w : SharpAtom J b → ℝ), Y.card ≤ sharpSteps b ∧
      (∀ i ∈ Y, |w i| ≤ (sharpSteps b:ℝ)) ∧
      (dual J).cube (fun y => ((Huber.normalized R
        (Huber.residual W Y w (fun A => A.read)) y:ℝ):ℂ)) ≤ exp (-(b^40)) ∧
      avg univ (fun y => |Huber.residual W Y w (fun A => A.read) y -
        R * Huber.normalized R (Huber.residual W Y w (fun A => A.read)) y|) ≤ 1/R := by
  have hr0 : 0 < R := lt_of_lt_of_le one_pos hR
  have he := Huber.initial (s := (univ : Finset (Residue J))) univ_nonempty
    hr0.le (fun i _ => hw i)
  have hg1 : exp (-(sharpGap b)) ≤ 1 :=
    exp_le_one_iff.mpr (neg_nonpos.mpr (sharpGap_nonneg hD))
  obtain ⟨Y,w,hy,hu,ho,hf⟩ := Huber.learn univ univ_nonempty
    (fun A : SharpAtom J b => A.read)
    (fun _ => True)
    (fun W => (dual J).cube (fun y => (W y:ℂ)) ≤ exp (-(b^40)))
    hR (exp_pos (-(sharpGap b))).le hg1
    (fun i _ x _ => i.toAtom.read_cap x)
    (fun g hg h₀ => by
      obtain ⟨A,hA⟩ := sharp_atom_inverse hD hn hi hg (le_of_lt (lt_of_not_ge h₀))
      exact ⟨A,trivial,hA⟩)
    (he.trans_lt (sharp_steps b))
  exact ⟨Y,w,hy,fun i hi => (hu i hi).2,ho,Huber.mean_tail hr0 (hf.trans he)⟩

end DX
end FourTerm
