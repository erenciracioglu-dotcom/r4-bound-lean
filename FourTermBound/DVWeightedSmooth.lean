module

public import FourTermBound.DVPeriodicExtension

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local
variable {α β : Type} {n : ℕ} {b : ℝ} {s : Finset α} {g : α → ℂ}
  {X Y : α → Vec n}

def matched (s : Finset α) (g : α → ℂ) (X Y : α → Vec n) (b : ℝ) :=
  ∀ u : Pt n, smallRow u (exp (b^5)) →
    ‖cavg s (fun i => g i * Fourier.character u (X i)) -
      cavg s (fun i => g i * Fourier.character u (Y i))‖ ≤ 2 * exp (-(b^9))

lemma weighted_series (g : α → ℂ) (X : α → Vec n) (s : Finset α)
    (r : Finset (Pt n)) (c : Pt n → ℂ) :
    cavg s (fun i => g i * ∑ u ∈ r, c u * Fourier.character u (X i)) =
      ∑ u ∈ r, c u * cavg s (fun i => g i * Fourier.character u (X i)) := by
  simp only [cavg,div_eq_mul_inv,← mul_assoc,mul_sum,← sum_mul]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem weighted_compare {F : Vec n → ℝ} (hF : Smooth F b) (hb : 100 ≤ b)
    (hs : s.Nonempty) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1) (h : matched s g X Y b) :
    ‖cavg s (fun i => g i * F (X i)) - cavg s (fun j => g j * F (Y j))‖ ≤ exp (-(b^3)) := by
  obtain ⟨r,c,hr,hc,he⟩ := hF.expand hb
  let G (x : Vec n) := ∑ u ∈ r, c u * Fourier.character u x
  have hl (Z : α → Vec n) :
      ‖cavg s (fun i => g i * F (Z i)) - cavg s (fun i => g i * G (Z i))‖ ≤ exp (-(b^4)) := by
    apply cavg.dist hs
    intro i hi
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hg i hi)).trans (he _)
  have h₁ := hl X
  have h₂ := hl Y
  have h₃ : ‖cavg s (fun i => g i * G (X i)) - cavg s (fun j => g j * G (Y j))‖ ≤
      exp (b^6) * (2 * exp (-(b^9))) := by
    unfold G
    rw [weighted_series,weighted_series,← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (by positivity))
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro u hu
    rw [← mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc u hu).2).trans (h u (hc u hu).1)
  apply le_trans _ (price hb)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cavg s (fun i => g i * G (X i))) _).trans
  refine add_le_add h₁ ?_
  apply (norm_sub_le_norm_sub_add_norm_sub _ (cavg s (fun j => g j * G (Y j))) _).trans
  rw [norm_sub_rev] at h₂
  exact add_le_add h₃ h₂


theorem compare_on {p : β → Vec n} {f : β → ℝ} {u v : α → β}
    (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) (hf : ∀ y, 0 ≤ f y ∧ f y ≤ 1)
    (hl : ∀ y z r, 0 ≤ r → bounds (p y) (p z) r → |f y - f z| ≤ exp b*r)
    (hs : s.Nonempty) (hg : ∀ i ∈ s, ‖g i‖ ≤ 1)
    (h : matched s g (fun i => p (u i)) (fun i => p (v i)) b) :
    ‖cavg s (fun i => g i * f (u i)) - cavg s (fun j => g j * f (v j))‖ ≤ exp (-(b^3)) := by
  simpa only [ext_equal (exp_pos b).le hf hl] using
    weighted_compare (ext_smooth hn hf p) hb hs hg h

end DM
end FourTerm
