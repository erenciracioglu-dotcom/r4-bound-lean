module

public import FourTermBound.DVDFGram

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open scoped ComplexConjugate
namespace DF.Fourier
variable {α β : Type} {s : Finset α} {Γ : Finset (α → ℂ)} {F G χ ψ : α → ℂ}
  {a b δ r L : ℝ}


lemma point_cost (x y : ℂ) (hx : ‖x‖ ≤ 1) :
    ((x-y).re)^2 ≤ 1-2*((x-y)*conj y).re := by
  have hh := pow_le_pow_left₀ (norm_nonneg x) hx 2
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,one_pow] at hh
  simp only [Complex.sub_re,Complex.mul_re,Complex.sub_im,Complex.conj_re,Complex.conj_im]
  linarith only [hh,sq_nonneg y.re,sq_nonneg y.im,sq_nonneg (x.im-y.im)]

variable (h : Gram s Γ δ)
include h

lemma Gram.mixed (hf : ∀ x ∈ s, ‖F x‖ ≤ 1) :
    ‖coeff s (residual s Γ F) (project s Γ F)‖ ≤ (Γ.card:ℝ)^2*δ := by
  rw [coeff_right]
  apply (norm_sum_le _ _).trans
  rw [sq,mul_assoc,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro ψ hy
  rw [norm_mul,Complex.norm_conj]
  exact (mul_le_of_le_one_right (norm_nonneg _) (h.cap hf hy)).trans (h.accuracy hf hy)

lemma Gram.cost (hf : ∀ x ∈ s, ‖F x‖ ≤ 1) :
    avg s (fun x => ((residual s Γ F x).re)^2) ≤ 1+2*((Γ.card:ℝ)^2*δ) := by
  have ht : avg s (fun x => ((residual s Γ F x).re)^2) ≤
      1-2*(coeff s (residual s Γ F) (project s Γ F)).re := by
    rw [coeff,cavg.re,← avg.mul,← avg.const h.present 1,← avg.sub]
    exact avg.mono fun x hx => point_cost _ _ (hf x hx)
  have he := (Complex.abs_re_le_norm _).trans (h.mixed hf)
  linarith only [ht,(abs_le.mp he).1]

lemma Gram.sup (hf : ∀ x ∈ s, ‖F x‖ ≤ 1) {x : α} (hx : x ∈ s) :
    ‖project s Γ F x‖ ≤ Γ.card := by
  apply (norm_sum_le _ _).trans
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans
  · simp
  intro ψ hy
  rw [norm_mul,h.unit ψ hy x hx,mul_one]
  exact h.cap hf hy

end DF.Fourier
end FourTerm
