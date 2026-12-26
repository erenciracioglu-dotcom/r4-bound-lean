module

public import FourTermBound.DVCMean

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


def coeff (s : Finset α) (F χ : α → ℂ) := cavg s (fun x => F x*conj (χ x))

def project (s : Finset α) (Γ : Finset (α → ℂ)) (F : α → ℂ) (x : α) :=
  ∑ χ ∈ Γ, coeff s F χ * χ x

def residual (s : Finset α) (Γ : Finset (α → ℂ)) (F : α → ℂ) (x : α) :=
  F x - project s Γ F x

structure Gram (s : Finset α) (Γ : Finset (α → ℂ)) (δ : ℝ) : Prop where
  present : s.Nonempty
  unit : ∀ χ ∈ Γ, ∀ x ∈ s, ‖χ x‖ = 1
  cross : ∀ χ ∈ Γ, ∀ ψ ∈ Γ, χ ≠ ψ → ‖coeff s χ ψ‖ ≤ δ
  nonneg : 0 ≤ δ

lemma sum_mean (s : Finset α) (t : Finset β) (u : β → α → ℂ) :
    cavg s (fun x => ∑ i ∈ t, u i x) = ∑ i ∈ t, cavg s (u i) := by
  simp only [cavg,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]

lemma coeff_sub (s : Finset α) (F G χ : α → ℂ) :
    coeff s (fun x => F x-G x) χ = coeff s F χ - coeff s G χ := by
  simp only [coeff,sub_mul,cavg.sub]

lemma coeff_left (s : Finset α) (Γ : Finset (α → ℂ)) (F χ : α → ℂ) :
    coeff s (project s Γ F) χ = ∑ ψ ∈ Γ, coeff s F ψ * coeff s ψ χ := by
  simp only [coeff,project,sum_mul,mul_assoc,sum_mean,cavg.mul]

lemma coeff_right (s : Finset α) (Γ : Finset (α → ℂ)) (F G : α → ℂ) :
    coeff s G (project s Γ F) = ∑ ψ ∈ Γ, coeff s G ψ * conj (coeff s F ψ) := by
  simp only [coeff,project,map_sum,map_mul,mul_sum]
  simp_rw [mul_comm (conj (cavg _ _)),← mul_assoc]
  rw [sum_mean]
  exact sum_congr rfl fun _ _ => cavg.mul_right _ _ _

variable (h : Gram s Γ δ)
include h

lemma Gram.diag (hx : χ ∈ Γ) : coeff s χ χ = 1 := by
  apply Eq.trans _ (cavg.const h.present 1)
  apply cavg.congr
  intro x ht
  rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,h.unit χ hx x ht]
  simp

lemma Gram.cap (hf : ∀ x ∈ s, ‖F x‖ ≤ 1) (hx : χ ∈ Γ) : ‖coeff s F χ‖ ≤ 1 := by
  apply cavg.norm_le h.present
  intro x ht
  rw [norm_mul,Complex.norm_conj,h.unit χ hx x ht,mul_one]
  exact hf x ht

lemma Gram.accuracy (hf : ∀ x ∈ s, ‖F x‖ ≤ 1) (hx : χ ∈ Γ) :
    ‖coeff s (residual s Γ F) χ‖ ≤ Γ.card*δ := by
  unfold residual
  rw [coeff_sub,coeff_left]
  have he : coeff s F χ = ∑ ψ ∈ Γ, if ψ = χ then coeff s F χ else 0 := by simp [hx]
  conv_lhs => arg 1; lhs; rw [he]
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro ψ hy
  by_cases ha : ψ = χ
  · subst ψ
    simpa only [ite_true,h.diag hx,mul_one,sub_self,norm_zero] using h.nonneg
  rw [ite_eq_right ha,zero_sub,norm_neg,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.cap hf hy)).trans (h.cross _ hy _ hx ha)

end DF.Fourier
end FourTerm
