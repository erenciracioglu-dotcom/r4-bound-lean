module

public import FourTermBound.DVDFReplace
public import FourTermBound.DVDFTranslate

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


lemma real_linear (B : Finset (Pt n)) (M : Finset ℕ) (E F : Pt n → ℝ) (a : ℝ) (x : Pt n) :
    approx B M (fun y => E y-a*F y) x = approx B M E x - a*approx B M F x := by
  simp only [approx,project,coeff,Complex.ofReal_sub,Complex.ofReal_mul,sub_mul,
    mul_assoc,cavg.sub,cavg.mul,sum_sub_distrib,← mul_sum,Complex.sub_re,Complex.mul_re,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

lemma full_cap (h : Moduli b M) (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b)
    (hp : B.Nonempty) (hf : ∀ x ∈ B, |F x| ≤ a) (x : Pt n) (ha : 0 ≤ a) :
    |approx B M F x| ≤ exp (b^20)*a := by
  apply (Complex.abs_re_le_norm _).trans
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => a) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (h.count hb hn) ha
  intro χ hχ
  obtain ⟨q,_,hh⟩ := h.range n _ hχ
  rw [norm_mul,hh.unit,mul_one]
  apply cavg.norm_le hp
  intro y hy
  rw [norm_mul,Complex.norm_conj,hh.unit,mul_one,Complex.norm_real,Real.norm_eq_abs]
  exact hf y hy

lemma surrogate_linear (P : Mesh.Partition I b) (M : Finset ℕ) (f g : Pt I.n → ℝ)
    (a : ℝ) (x : Pt I.n) : P.surrogate M (fun y => f y-a*g y) x =
    P.surrogate M f x-a*P.surrogate M g x := by
  simp only [Mesh.Partition.surrogate,onBox,real_linear]
  split <;> ring

open Mesh.Partition
lemma score_linear {m : ℕ} (P : Mesh.Partition I b) (M : Finset ℕ)
    (U : Fin I.n → ℕ) (S : Progressions m) (ω : DI.Sample.Path I.n m → ℝ)
    (f g : Pt I.n → ℝ) (a : ℝ) :
    score I U S ω (P.surrogate M f) - a*score I U S ω (P.surrogate M g) =
      score I U S ω (P.surrogate M (fun y => f y-a*g y)) := by
  rw [score,score,score,← Rule.mul,← Rule.sub]
  apply Rule.congr
  intro z _
  rw [mul_left_comm a,← mul_sub]
  simp only [Paths.sampled,surrogate_linear,avg.sub,avg.mul]

end DF.Translate
end FourTerm
