module

public import FourTermBound.DVDFLinearity
public import FourTermBound.DVDFGate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DI.Sample
namespace DF.Translate
variable {I J : Box} {n m N D q : ℕ} {a b c u ε r L : ℝ}
  {E F : Pt n → ℝ} {x y : Pt n} {T : Progressions m} {z w : Pt m}
  {V W : Slopes n m} {C : Progressions n} {U : Fin I.n → ℕ}
  {S : Progressions J.n} {M : Finset ℕ} {f g : Pt I.n → ℝ}

open DF.Fourier
variable {B : Finset (Pt n)} {Λ : Finset (Pt n → ℂ)} {χ : Pt n → ℂ}

open scoped ComplexConjugate
variable {R : Progressions m}


def kept (B : Finset (Pt n)) (M : Finset ℕ) (F : Pt n → ℝ)
    (T : Progressions m) (V : Slopes n m) (x : Pt n) :=
  (∑ χ ∈ frequencies n M, coeff B (fun y => (F y:ℂ)) χ * gate T V χ x).re

lemma coeff_bound (hp : B.Nonempty) (hf : ∀ x ∈ B, |F x| ≤ a) (h : Harmonic q χ) :
    ‖coeff B (fun y => (F y:ℂ)) χ‖ ≤ a := by
  apply cavg.norm_le hp
  intro y hy
  rw [norm_mul,Complex.norm_conj,h.unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact hf y hy

lemma restrict_test (h : Moduli b M) (hp : B.Nonempty) (hf : ∀ x ∈ B, |F x| ≤ a)
    (ha : 0 ≤ a) (T : Progressions m) (V : Slopes n m) (x : Pt n)
    (he : 0 ≤ ε) (he' : ε ≤ 1/10) (hr : R.step = 1)
    (hl : ∀ i, exp (b^18) ≤ ε*R.len i) :
    |avg R.support (fun z => approx B M F (x+displacement T V z)) -
      kept B M F T V x| ≤ (frequencies n M).card*(a*(2*ε*m)) := by
  simp only [approx,project,kept,← cavg.re,sum_mean,cavg.mul]
  rw [← Complex.sub_re,← sum_sub_distrib]
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro χ hχ
  obtain ⟨q,hq,hh⟩ := h.range n _ hχ
  rw [← mul_sub,norm_mul]
  exact mul_le_mul (coeff_bound hp hf hh) (restrict_character hh T V x he he' R hr
    (fun i => hq.trans (hl i))) (norm_nonneg _) ha

lemma restrict_top (h : Moduli b M) (hp : B.Nonempty) (hf : ∀ x ∈ B, |F x| ≤ a)
    (ha : 0 ≤ a) (T : Progressions m) (V : Slopes n m) (E : Pt n → ℝ)
    (hE : ∀ x, 0 ≤ E x ∧ E x ≤ 1) (he : 0 ≤ ε) (he' : ε ≤ 1/10)
    (hr : R.step = 1) (hl : ∀ i, exp (b^18) ≤ ε*R.len i) :
    avg R.support (fun z => avg B (fun x => E x * approx B M F (x+displacement T V z))) ≤
      avg B (fun x => E x*kept B M F T V x) + (frequencies n M).card*(a*(2*ε*m)) := by
  rw [avg.commute,← avg.const hp ((frequencies n M).card*(a*(2*ε*m))),← avg.add]
  apply avg.mono
  intro x _
  rw [avg.mul]
  have hu := (abs_le.mp (restrict_test h hp hf ha T V x he he' hr hl)).2
  have ht := mul_le_mul_of_nonneg_left hu (hE x).1
  have hh := mul_le_of_le_one_left (show 0 ≤ (frequencies n M).card*(a*(2*ε*m))
    by positivity) (hE x).2
  linarith only [ht,hh]

end DF.Translate
end FourTerm
