module

public import FourTermBound.DVTranslate

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
variable {α β : Type} {I : Box} {f : Pt I.n → ℂ} {i : Fin I.n} {θ : ℝ}

theorem geometric (hf : ∀ x, ‖f x‖ ≤ 1) (h : ∀ x, f (x+axis i) = wave θ * f x) :
    ‖cavg I.sites f‖ * |residual θ| ≤ 1/(I.H i:ℝ) := by
  have ht := I.unit_shift i f hf
  simp_rw [h] at ht
  rw [cavg.mul,← sub_one_mul,norm_mul] at ht
  have hl := mul_le_mul_of_nonneg_right (wave.lower θ) (norm_nonneg (cavg I.sites f))
  rw [show (2:ℝ)/I.H i = 2*(1/I.H i) by ring] at ht
  linarith only [hl,ht,div_nonneg zero_le_one (Nat.cast_nonneg (α:=ℝ) (I.H i))]

lemma avg.sq_le (s : Finset α) (hs : s.Nonempty) (f : α → ℝ) :
    (avg s f)^2 ≤ avg s (fun x => (f x)^2) := by
  have h : 0 ≤ avg s (fun x => (f x)^2 - (2*avg s f)*f x + (avg s f)^2) := by
    apply avg.nonneg
    intro x _
    linarith only [sq_nonneg (f x-avg s f)]
  rw [avg.add,avg.sub,avg.mul,avg.const hs] at h
  linarith only [h]

lemma cavg.sq_le (s : Finset α) (hs : s.Nonempty) (f : α → ℂ) :
    ‖cavg s f‖^2 ≤ avg s (fun x => ‖f x‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (cavg.norm_le_avg s f) 2).trans (avg.sq_le s hs _)

lemma avg.swap (s : Finset α) (t : Finset β) (g : β → α → α → ℝ) :
    avg t (fun y => avg s (fun a => avg s (g y a))) =
      avg s (fun a => avg s (fun b => avg t (fun y => g y a b))) := by
  rw [avg.commute]
  exact avg.congr fun i _ => avg.commute _ _ _

theorem corr_bound (s : Finset α) (t : Finset β) (ht : t.Nonempty)
    (F : β → α → ℂ) :
    ‖cavg t (fun y => cavg s (F y))‖ ^ 2 ≤
      avg s (fun a => avg s (fun b => ‖cavg t (fun y => F y a * conj (F y b))‖)) := by
  apply (cavg.sq_le t ht _).trans
  simp_rw [cavg.square s]
  rw [avg.swap]
  refine avg.mono fun a _ => avg.mono fun b _ => ?_
  rw [← cavg.re]
  exact (le_abs_self _).trans (Complex.abs_re_le_norm _)

end FourTerm
