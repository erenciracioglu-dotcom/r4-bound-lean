module

public import FourTermBound.DVDMTest

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n : ℕ} {U : Fiber I d} {b : ℝ}

variable {α β : Type} {s : Finset α} {t : Finset β} {X : α → Vec d} {Y : β → Vec d}

def same (s : Finset α) (t : Finset β) (X : α → Vec d) (Y : β → Vec d) (b : ℝ) :=
  ∀ u : Pt d, smallRow u (exp (b^5)) →
    ‖cavg s (fun i => character u (X i)) - cavg t (fun j => character u (Y j))‖ ≤
      2 * exp (-(b^9))

lemma series (X : α → Vec d) (s : Finset α) (r : Finset (Pt d)) (c : Pt d → ℂ) :
    cavg s (fun i => ∑ u ∈ r, c u * character u (X i)) =
      ∑ u ∈ r, c u * cavg s (fun i => character u (X i)) := by
  simp only [cavg,div_eq_mul_inv,← mul_assoc,mul_sum,← sum_mul]
  rw [sum_comm]

lemma price (hb : 100 ≤ b) :
    exp (-(b^4)) + (exp (b^6) * (2 * exp (-(b^9))) + exp (-(b^4))) ≤ exp (-(b^3)) := by
  have h₁ : 1 ≤ b := by linarith only [hb]
  have h₂ : exp (b^6) * exp (-(b^9)) ≤ exp (-(b^4)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 6 < 9),pow_le_pow_right₀ h₁ (by decide : 4 ≤ 6),
      pow_nonneg (show 0 ≤ b by linarith) 6]
  have h₃ : exp 4 * exp (-(b^4)) ≤ exp (-(b^3)) := by
    rw [← exp_add,exp_le_exp]
    linarith only [power_step hb (by decide : 3 < 4),one_le_pow₀ h₁ (n:=3)]
  linarith only [h₂,h₃,mul_le_mul_of_nonneg_right (add_one_le_exp 4) (exp_pos (-(b^4))).le,
    exp_pos (-(b^4))]

theorem compare {F : Vec d → ℝ} (hF : Smooth F b) (hb : 100 ≤ b)
    (hs : s.Nonempty) (ht : t.Nonempty) (h : same s t X Y b) :
    |avg s (fun i => F (X i)) - avg t (fun j => F (Y j))| ≤ exp (-(b^3)) := by
  obtain ⟨r,c,hr,hc,he⟩ := hF.expand hb
  let G (x : Vec d) := ∑ u ∈ r, c u * character u x
  have h₁ := cavg.dist (f:=fun i => (F (X i):ℂ)) (g:=fun i => G (X i)) hs
    (fun i _ => he (X i))
  have h₂ := cavg.dist (f:=fun j => (F (Y j):ℂ)) (g:=fun j => G (Y j)) ht
    (fun j _ => he (Y j))
  have h₃ : ‖cavg s (fun i => G (X i)) - cavg t (fun j => G (Y j))‖ ≤
      exp (b^6) * (2 * exp (-(b^9))) := by
    unfold G
    rw [series,series,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro u hu
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc u hu).2).trans (h u (hc u hu).1)
  rw [← Real.norm_eq_abs,← Complex.norm_real,Complex.ofReal_sub,← cavg.cast,← cavg.cast]
  apply le_trans _ (price hb)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cavg s (fun i => G (X i))) _).trans
  refine add_le_add h₁ ?_
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cavg t (fun j => G (Y j))) _).trans
  rw [norm_sub_rev] at h₂
  exact add_le_add h₃ h₂

end DM
end FourTerm
