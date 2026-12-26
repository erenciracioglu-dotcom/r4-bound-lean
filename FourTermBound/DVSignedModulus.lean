module

public import FourTermBound.DVWeightedSmooth

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
open Grid Local Fourier
variable {I : Box} {d n q : ℕ} {U : Fiber I d} {b : ℝ}

variable {α β : Type} {s : Finset α}

theorem signed_on {p : β → Vec n} {f : β → ℝ} {u v : α → β}
    (hb : 100 ≤ b) (hn : (n:ℝ) ≤ b) (hf : ∀ y, |f y| ≤ exp b)
    (hl : ∀ y z r, 0 ≤ r → bounds (p y) (p z) r → |f y-f z| ≤ exp b * (exp b*r))
    (hs : s.Nonempty)
    (h : matched s (fun _ => 1) (fun i => p (u i)) (fun i => p (v i)) b) :
    |avg s (fun i => f (u i)) - avg s (fun i => f (v i))| ≤ exp (-(b^2)) := by
  let g (y : β) := (f y + exp b)/(2*exp b)
  have hp : 0 < 2*exp b := by positivity
  have hg (y) : 0 ≤ g y ∧ g y ≤ 1 := by
    have ht := abs_le.mp (hf y)
    exact ⟨div_nonneg (by linarith only [ht]) hp.le,(div_le_one hp).mpr (by linarith only [ht])⟩
  have hh (y z : β) (r : ℝ) (hr : 0 ≤ r) (hc : bounds (p y) (p z) r) :
      |g y - g z| ≤ exp b*r := by
    rw [show g y - g z = (f y-f z)/(2*exp b) by
      unfold g;rw [← sub_div,add_sub_add_right_eq_sub],abs_div,abs_of_pos hp,div_le_iff₀' hp]
    exact (hl _ _ _ hr hc).trans (mul_le_mul_of_nonneg_right
      (by linarith only [exp_pos b]) (by positivity))
  have hc := compare_on (p:=p) (u:=u) (v:=v) (g:=fun _ => 1) hb hn hg hh hs
    (fun _ _ => norm_one.le) h
  simp only [one_mul,cavg.cast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs] at hc
  have he (w : α → β) :
      avg s (fun i => f (w i)) = 2*exp b*avg s (fun i => g (w i)) - exp b := by
    apply eq_sub_iff_add_eq.mpr
    have h₁ : 2*exp b*avg s (fun i => g (w i)) =
        avg s (fun i => f (w i)+exp b) := by
      rw [← avg.mul]
      exact avg.congr fun i _ => mul_div_cancel₀ _ hp.ne'
    rw [h₁,avg.add,avg.const hs]
  rw [he u,he v,sub_sub_sub_cancel_right,← mul_sub,abs_mul,abs_of_pos hp]
  apply (mul_le_mul_of_nonneg_left hc hp.le).trans
  have ht : 2 ≤ exp b := by linarith only [hb,add_one_le_exp b]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht (exp_pos _).le)
    (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 2 < 3),show b ≤ b^2 by nlinarith only [hb],hb]

end DM
end FourTerm
