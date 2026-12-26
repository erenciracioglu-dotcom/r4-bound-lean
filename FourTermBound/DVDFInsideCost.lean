module

public import FourTermBound.DVDFJointAtom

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

variable {s u : Finset β} {i : β}

lemma Coupled.inside_price (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms) :
    ∑ u ∈ t.powerset, |P.inside u w y| ≤ exp (2*B^15) := by
  have he := one_le_exp (sq_nonneg B)
  have hu : 2 ≤ exp (B^2) := by nlinarith only [add_one_le_exp (B^2),hp.large]
  have hl : ∑ u ∈ t.powerset, |P.inside u w y| =
      ∏ i ∈ t, (|P.entryAt i (w i) (y i)|+1) := by
    simp only [inside,abs_prod,prod_add_one]
  rw [hl]
  apply le_trans _ (show exp (2*B^2)^t.card ≤ exp (2*B^15) from by
    rw [← exp_nat_mul,exp_le_exp]
    linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg B)])
  rw [← prod_const]
  apply prod_le_prod₀ (fun _ _ => by positivity)
  intro i hi
  have hc : |P.entryAt i (w i) (y i)| ≤ exp (B^2) :=
    (h.channels _ (ht hi)).price (hw _ hi) (hy _ hi) he (hp.inverses _ _ (hw _ hi))
  rw [two_mul,exp_add]
  nlinarith only [hc,hu]

lemma inside_error (hb : 100 ≤ B) :
    exp (2*B^15)*exp (-(B^16)/2) ≤ exp (-(B^16)/4) := by
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right (show 8 ≤ B by linarith only [hb])
    (show 0 ≤ B^15 by positivity)]

lemma Coupled.cost (h : Coupled P) (hp : Precision P.μ P.m P.X B j)
    (ht : t ⊆ P.s) (hk : (t.card:ℝ) ≤ B^13)
    (hw : ∀ i ∈ t, w i ∈ (P.μ i).atoms) (hy : ∀ i ∈ t, y i ∈ (P.ν i).atoms)
    (hf : Frame (P.cut t w y) B k) (hr : B^16 ≤ P.r)
    (ha : admissible P.m a) (hb : admissible P.n b) :
    |(∑ u ∈ t.powerset, P.inside u w y * (P.cut t w y).shifted a b u.card) -
      P.density t w y * (P.cut t w y).pairing a b| ≤ exp (-(B^16)/4) := by
  rw [density_sum,sum_mul,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ ((mul_le_mul_of_nonneg_right (h.inside_price hp ht hk hw hy)
    (exp_pos _).le).trans (inside_error hp.large))
  rw [sum_mul]
  apply sum_le_sum
  intro u hu
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf.shift (h.lists.cut t w y) ha hb hr
    ((Nat.cast_le.mpr (card_le_card (mem_powerset.mp hu))).trans hk)) (abs_nonneg _)


end Link
end DF.Tensor
end FourTerm
