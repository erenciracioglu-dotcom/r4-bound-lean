module

public import FourTermBound.DVDFPairSubsets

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

theorem Frame.order (h : Frame P B j) (hf : Lists P) (ha : admissible P.m a)
    (hb : admissible P.n b) (hk : k ≤ P.r) :
    ∑ u ∈ powersetCard k P.s, |P.localTerm u a b| ≤
      ((B^16)⁻¹)^k * 3 := by
  have hB := h.site.large
  have hA := h.site.mass_cap P.z (fun x hx => (ha x hx).2)
  have hD := h.path.mass_cap P.y (fun x hx => (hb x hx).2)
  have he : 2 ≤ exp (B^2) := by nlinarith only [hB,add_one_le_exp (B^2)]
  have hg : exp (-(B^19)/2) ≤ 1 := exp_le_one_iff.mpr (by
    linarith only [show 0 ≤ B^19 by positivity])
  rw [← hf.order _ _ _ abs abs_zero]
  have ht : (Fintype.card (Fin k):ℝ) ≤ 2*B^16 := by
    rw [Fintype.card_fin]
    exact (Nat.cast_le.mpr hk).trans h.size
  apply (high_pair h.site.accuracy h.path.accuracy ht P.z P.y h.site.more h.path.more
    (hA.trans he) (hD.trans he) ha hb (by positivity) h.gain (h.inj k) (h.unique k)).trans
  rw [Fintype.card_fin,mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith only [hg,hA,hD]

lemma band_price (hb : 100 ≤ B) (hk : (k:ℝ) ≤ 2*B^16) :
    ((k:ℝ)+1) * (exp (-(B^16))*3) ≤ exp (-(B^16)/2) := by
  have hh : ((k:ℝ)+1)*3 ≤ exp (B^16/2) := by
    have h0 : 10 ≤ B^16/4 := by
      linarith only [hb,show B ≤ B^16 from le_self_pow₀ (by linarith only [hb]) (by decide)]
    have ht := add_one_le_exp (B^16/4)
    rw [show B^16/2 = B^16/4+B^16/4 by ring,exp_add]
    have h1 : 100 ≤ B^16/4 := by
      nlinarith only [hb,pow_le_pow_right₀ (show 1 ≤ B by linarith only [hb])
        (by decide : (2:ℕ) ≤ 16)]
    nlinarith only [ht,h0,h1,hk]
  rw [mul_comm _ 3,← mul_assoc]
  apply (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith


end Link
end DF.Tensor
end FourTerm
