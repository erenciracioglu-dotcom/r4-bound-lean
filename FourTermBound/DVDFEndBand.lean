module

public import FourTermBound.DVDFBandPrice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DF.Tensor
open Function
variable {α β δ κ Ω Ξ : Type} [DecidableEq α] [DecidableEq β] [DecidableEq δ]
  [Fintype β] {a d : Ω → ℝ} {b : Ξ → ℝ} {B c C D : ℝ} {k : ℕ}

namespace Link
variable {P : Link Ω Ξ β α δ}

open Peel
variable {t : Finset β} {w : β → α} {y : β → δ} {j : ℕ} {l v : ℝ}

/-- Charge j places to the terms from the fixed coordinates. -/
def shifted (P : Link Ω Ξ β α δ) (a : Ω → ℝ) (b : Ξ → ℝ) (j : ℕ) :=
  ∑ t ∈ shortSets P.s P.r, if j+t.card ≤ P.r then P.localTerm t a b else 0

theorem Frame.shift (h : Frame P B k) (hf : Lists P) (ha : admissible P.m a)
    (hb : admissible P.n b) (hr : B^16 ≤ P.r) (hj : (j:ℝ) ≤ B^13) :
    |P.shifted a b j - P.pairing a b| ≤ exp (-(B^16)/2) := by
  have hB := h.site.large
  have hi : 2*(j:ℝ) ≤ B^16 := by
    have hh : B^14 = B*B^13 := by ring
    have he := pow_le_pow_right₀ (show 1 ≤ B by linarith only [hB]) (by decide : (14:ℕ) ≤ 16)
    linarith only [hj,he,hh,mul_le_mul_of_nonneg_right
      (show 2 ≤ B by linarith only [hB]) (show 0 ≤ B^13 by positivity)]
  rw [shifted,hf.pair,← sum_sub_distrib,by_size]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (band_price hB h.size)
  have he : ((P.r:ℝ)+1)*(exp (-(B^16))*3) =
      ∑ _i ∈ range (P.r+1), exp (-(B^16))*3 := by
    rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one]
  rw [he]
  apply sum_le_sum
  intro i hi'
  by_cases ht : j+i ≤ P.r
  · rw [sum_eq_zero fun t ht' => by
      rw [(mem_powersetCard.mp ht').2,ite_eq_left ht,sub_self],abs_zero]
    positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (show 0 ≤ (B^16)⁻¹ by positivity) (damping_small hB) i |>.trans
      (show exp (-2)^i ≤ exp (-(B^16)) from by
        rw [← exp_nat_mul,exp_le_exp]
        have hn : (P.r:ℝ) < (j:ℝ)+i := by exact_mod_cast (lt_of_not_ge ht)
        linarith only [hn,hi,hr])) (by norm_num : (0:ℝ) ≤ 3))
  apply le_trans _ (h.order hf ha hb (Nat.le_of_lt_succ (mem_range.mp hi')))
  exact le_of_eq (sum_congr rfl fun t ht' => by
    rw [(mem_powersetCard.mp ht').2,ite_eq_right ht,zero_sub,abs_neg])


end Link
end DF.Tensor
end FourTerm
