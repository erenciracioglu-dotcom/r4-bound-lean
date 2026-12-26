module

public import FourTermBound.DVPolarMode

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DM
variable {κ : Type} [Fintype κ] [DecidableEq κ] {I : Box} {b : ℝ}
  {S : Fin I.n → κ → Finset ℤ}
variable {k : ℝ} {d D : ℕ} {U : Fiber I d} {r : Pt d} {a c : κ → ℤ}
variable {F : Panel I.n κ → ℂ}

open DK Grid
variable {o : κ} {R : κ → κ → Pt d}

omit [DecidableEq κ] in
theorem contract_size (hb : 100 ≤ b) (hk : b^4 ≤ k) (hs : Rows I S b)
    (hR : ∀ s t, smallRow (R s t) (exp b))
    (ha : ∀ t, |(a t:ℝ)| ≤ exp b) (hc : ∀ t, |(c t:ℝ)| ≤ exp b) :
    smallRow (contract R a c) (exp k) := by
  intro j
  simp only [contract,Int.cast_sum,Int.cast_mul,Int.cast_add]
  have he (s t : κ) : |(a s:ℝ) * c t| ≤ exp b * exp b := by
    rw [abs_mul]
    exact mul_le_mul (ha s) (hc t) (abs_nonneg _) (exp_pos _).le
  have ht (s t : κ) :
      |((a s:ℝ)*c t + a t*c s)*R s t j| ≤ exp (4*b) := by
    rw [abs_mul]
    apply (mul_le_mul ((abs_add_le _ _).trans (add_le_add (he s t) (he t s))) (hR s t j)
      (abs_nonneg _) (by positivity)).trans
    rw [← two_mul]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (show 2 ≤ exp b by linarith only [hb,add_one_le_exp b]) (by positivity)) (exp_pos _).le).trans
    rw [← exp_add,← exp_add,← exp_add,exp_le_exp]
    linarith only
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum fun s _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun t _ => ht s t)).trans
  simp only [sum_const,nsmul_eq_mul,card_univ]
  apply (mul_le_mul hs.dim (mul_le_mul_of_nonneg_right hs.dim (exp_pos _).le)
    (by positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  have h' := power_step hb (by decide : 1 < 4)
  rw [pow_one] at h'
  linarith only [h',hk,hb]

omit [DecidableEq κ] [Fintype κ] in
lemma Delta.offset {φ : Panel I.n κ → ℝ} (h : Delta U D r a c φ) (Y : Panel I.n κ) :
    Delta U D r a c (fun X => φ (X+Y)) := by
  intro i j X y z
  simpa only [add_right_comm _ Y (stepRow i a y),add_right_comm _ Y (stepRow j c z)] using
    h i j (X+Y) y z

end DM
end FourTerm
