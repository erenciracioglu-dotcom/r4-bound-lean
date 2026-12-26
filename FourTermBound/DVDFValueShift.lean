module

public import FourTermBound.DVDFWholePeriod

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

variable {V : Progressions n} {M : Finset ℕ}

lemma value_shift (h : Harmonic q Z) (S : Progressions m) (R : Slopes n m)
    (x z u : Pt n) : value S (R,u+x) (u+z) Z = value S (R,x) z Z := by
  have hh : Z u * conj (Z u) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit]
    simp
  simp only [value,gate,h.add,map_mul]
  split
  · rw [mul_mul_mul_comm,hh,one_mul]
  rw [zero_mul,zero_mul]

lemma kept_value (T : Finset (Pt n)) (M : Finset ℕ) (a : Pt n → ℝ) (S : Progressions m)
    (R : Slopes n m) (x : Pt n) :
    kept T M a S R x = avg T (fun z =>
      a z * ∑ Z ∈ frequencies n M, value S (R,x) z Z) := by
  simp only [kept,DF.Fourier.coeff,← cavg.mul_right]
  rw [← sum_mean,cavg.re]
  apply avg.congr
  intro z _
  rw [Complex.re_sum,mul_sum]
  apply sum_congr rfl
  intro Z _
  rw [mul_assoc,mul_comm _ (gate _ _ _ _),Complex.re_ofReal_mul]
  rfl

lemma kept_local (hp : ∀ q ∈ M, 0 < q) (hv : V.step = 1)
    (a : Pt n → ℝ) (S : Progressions m) (R : Slopes n m) (x : Pt n) :
    kept V.support M a S R (V.point x) = avg V.box.sites (fun z =>
      a (V.point z) * ∑ Z ∈ frequencies n M, value S (R,x) z Z) := by
  rw [kept_value,real_avg]
  apply avg.congr
  intro z _
  refine congrArg (_ * ·) (sum_congr rfl fun Z hZ => ?_)
  obtain ⟨q,hq,hZ⟩ := mem_biUnion.mp hZ
  have hz := (mem_spectrum (hp q hq)).mp hZ
  have he (w : Pt n) : V.point w = V.base+w := by
    ext j
    simp [Progressions.point,hv]
  rw [he,he,value_shift hz]

end DF.Residues
end FourTerm
