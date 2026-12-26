module

public import FourTermBound.DVSiteMixture

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DN
variable {p d C : ℕ} {w t c δ : ℝ} {I : Box} {U : Fiber I d} {f : Pt I.n → ℝ}

variable {n a l m : ℕ} {b : ℝ}

open DT

variable {A : Chart p w U}

namespace LiftLaw
open DP
open scoped ComplexConjugate
variable {r s : ℝ} {τ : Pt I.n → ℂ}

variable {g g₁ g₂ : Pt I.n → ℂ} {l₁ l₂ : ℝ}

variable {a₀ : Pt I.n → ℝ} (D : Scalar A b a₀)

def realModel (D : Scalar A b a₀) (x : Pt I.n) : ℂ := ↑(sumAt (rate b) D.g x)

lemma atom_price {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rate b:ℂ)*(z/2)‖ = rate b/2 := by
  rw [norm_mul,norm_div,hz,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (rate_pos b),show ‖(2:ℂ)‖ = (2:ℝ) by simp]
  ring

theorem real_expansion (hb : 100 ≤ b) :
    Mixture A (b^10000) (exp (b^9001)) (realModel D) := by
  choose u z hu hz he using fun i => (D.atoms i).expand
  apply Mixture.pack
    (Sum.elim (fun i => (rate b:ℂ)*(z i/2)) (fun i => (rate b:ℂ)*(conj (z i)/2)))
    (Sum.elim u (fun i x => conj (u i x)))
  · have hc (i) : ‖conj (z i)‖ = 1 := by rw [RCLike.norm_conj,hz]
    simp only [Fintype.card_sum,Fintype.card_fin,Nat.cast_add,Fintype.sum_sum_type,
      Sum.elim_inl,Sum.elim_inr,atom_price (hz _),atom_price (hc _),
      sum_const,card_univ,nsmul_eq_mul]
    linarith only [D.complex_price hb]
  · rintro (i|i)
    · exact (hu i).enlarge (fits_budget hb)
    · exact (hu i).conjugate.enlarge (fits_budget hb)
  intro x
  simp only [realModel,sumAt,Complex.ofReal_sum,Complex.ofReal_mul,he,
    Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_add,sum_add_distrib,mul_assoc]

lemma pair_price (hb : 100 ≤ b) :
    exp (b^9001) + exp (b^9001) ≤ exp (b^10000) := by
  rw [← two_mul]
  apply (mul_le_mul_of_nonneg_right (by linarith only [add_one_le_exp 1] : 2 ≤ exp 1)
    (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 9001 < 10000),
    one_le_pow₀ (by linarith only [hb] : 1 ≤ b) (n:=9001)]

end LiftLaw
end DN
end FourTerm
