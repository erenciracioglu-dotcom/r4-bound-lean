module

public import FourTermBound.DVHuberLoss

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DG.Huber
variable {R x y z : ℝ}

variable {α ι : Type} {s : Finset α} {f g : α → ℝ} {δ : ℝ} {n : ℕ}

def energy (s : Finset α) (R : ℝ) (f : α → ℝ) := avg s (fun x => loss R (f x))

lemma nonneg (hr : 0 ≤ R) (s : Finset α) (f : α → ℝ) :
    0 ≤ energy s R f :=
  avg.nonneg fun _ _ => positive hr _

lemma decrease (hs : s.Nonempty) (hr : 0 ≤ R)
    (hg : ∀ x ∈ s, |g x| ≤ 1) {a : ℝ} (ha : |a| = δ)
    (hc : δ^2 ≤ a * avg s (fun x => clip R (f x) * g x)) :
    energy s R (fun x => f x-a*g x) ≤ energy s R f - δ^2 := by
  have he (x) (hx : x ∈ s) : loss R (f x-a*g x) ≤
      loss R (f x) - 2*a*(clip R (f x)*g x)+δ^2 := by
    apply (move hr _ _).trans
    rw [show 2*clip R (f x)*(a*g x)=2*a*(clip R (f x)*g x) by ring]
    apply add_le_add le_rfl
    rw [← ha,← sq_abs (a*g x),abs_mul]
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_of_le_one_right (abs_nonneg _) (hg _ hx)) _
  apply (avg.mono he).trans
  rw [avg.add,avg.const hs,avg.sub,avg.mul,energy]
  linarith only [hc]

lemma descend (hs : s.Nonempty) (hr : 1 ≤ R) (hd : 0 ≤ δ)
    (hg : ∀ x ∈ s, |g x| ≤ 1)
    (hc : δ ≤ |avg s (fun x => clip R (f x)/R * g x)|) :
    ∃ a : ℝ, |a| = δ ∧ energy s R (fun x => f x-a*g x) ≤ energy s R f - δ^2 := by
  have hp : 0 < R := by linarith only [hr]
  simp only [div_eq_inv_mul,mul_assoc,avg.mul] at hc
  rw [abs_mul,abs_inv,abs_of_pos hp,← div_eq_inv_mul,le_div_iff₀ hp] at hc
  have he := (le_mul_of_one_le_right hd hr).trans hc
  rcases le_total 0 (avg s (fun x => clip R (f x)*g x)) with hh|hh
  · rw [abs_of_nonneg hh] at he
    refine ⟨δ,abs_of_nonneg hd,decrease hs hp.le hg (abs_of_nonneg hd) ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left he hd
  rw [abs_of_nonpos hh] at he
  have ha : |-δ| = δ := by rw [abs_neg,abs_of_nonneg hd]
  refine ⟨-δ,ha,decrease hs hp.le hg ha ?_⟩
  rw [sq,neg_mul,← mul_neg]
  exact mul_le_mul_of_nonneg_left he hd

end DG.Huber
end FourTerm
