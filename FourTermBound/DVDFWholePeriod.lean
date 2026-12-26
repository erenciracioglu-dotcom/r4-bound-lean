module

public import FourTermBound.DVDFSpectrum
public import FourTermBound.DVDFTestAverage

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing DQ
namespace DF.Residues
variable {β : Type} [DecidableEq β] {n m D q r : ℕ} {x z p o : Pt n}
  {t u s : Finset β} {i : β} {w y : β → Pt n} {L : β → ℕ} {B b : ℝ}

open DF.Fourier
variable {Z : Pt n → ℂ}

open DI.Sample DF.Translate
open scoped ComplexConjugate
variable {S : Progressions m} {A : DI.Sample.Path n m} {R : Slopes n m}

def value (S : Progressions m) (A : DI.Sample.Path n m) (z : Pt n) (Z : Pt n → ℂ) :=
  (gate S A.1 Z A.2 * conj (Z z)).re

def hit (q : ℕ) (S : Progressions m) (A : DI.Sample.Path n m) (z : Pt n) (v : Pt m) : ℝ :=
  if rems q z = rems q (A.2 + displacement S A.1 v) then ((q^n:ℕ):ℝ) else 0

lemma exact_gate (h : Harmonic q Z) (S : Progressions m) (R : Slopes n m) (x : Pt n) :
    gate S R Z x = cavg (cube m q) (fun v => Z (x + displacement S R v)) := by
  simp only [gate,h.add,cavg.mul]
  by_cases ht : Translate.fixed S R Z
  · rw [ite_eq_left ht]
    unfold Translate.fixed at ht
    simp only [ht,cavg.const (cube_nonempty m h.pos),mul_one]
  rw [ite_eq_right ht]
  unfold Translate.fixed at ht
  push Not at ht
  rw [(composed h S R).zero ht,mul_zero]

lemma exact_value (hq : 0 < q) (S : Progressions m) (A : DI.Sample.Path n m) (z : Pt n) :
    ∑ Z ∈ spectrum n q, value S A z Z = avg (cube m q) (hit q S A z) := by
  rw [DF.Fourier.spectrum,sum_image (tone_inj hq)]
  simp only [value,exact_gate (tone_harmonic hq _),← cavg.mul_right]
  rw [← Complex.re_sum,← sum_mean,cavg.re]
  apply avg.congr
  intro v _
  rw [orthogonal hq,hit]
  split <;> simp only [Complex.natCast_re,Complex.zero_re]

lemma hit_periodic (q : ℕ) (S : Progressions m) (A : DI.Sample.Path n m) (z : Pt n) :
    Cyclic q (hit q S A z) := by
  intro v w he
  rw [hit,hit,(matches_iff _ _ _).mp
    ((Matches.same q A.2).add (displ_match S A.1 he))]

end DF.Residues
end FourTerm
