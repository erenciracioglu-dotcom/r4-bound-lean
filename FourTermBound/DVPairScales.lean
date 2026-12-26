module

public import FourTermBound.DVManyRows

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DJ
open Grid Smoothing
variable {n a l d k C : ℕ} {b : ℝ} {R : Blocks n a l} {U : Progressions n}
  {F : Test d k} {g : Orbit n d k} {N : Vec a} {M : Fin a → ℕ}

def runLength (b : ℝ) := ⌈exp (b^30)⌉₊
def tagLoss (n k : ℕ) (w : ℝ) := k*(((n:ℝ)+1)*(21*w))

lemma length_pos (b : ℝ) : 0 < runLength b := Nat.ceil_pos.mpr (exp_pos _)

lemma length_hi (hb : 100 ≤ b) : (runLength b:ℝ) ≤ exp (b^31) := by
  apply (Nat.ceil_lt_add_one (exp_pos _).le).le.trans
  apply le_trans (b:=exp 1*exp (b^30))
  · linarith only [one_le_exp (show 0 ≤ b^30 by positivity),
      mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
        (exp_pos (b^30)).le]
  rw [← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 30 < 31),one_le_pow₀
    (by linarith only [hb] : 1 ≤ b) (n:=30)]

lemma linear_long (h : Input C b R U F N) (hb : 100 ≤ b) (i : Fin a) :
    exp (b^100) ≤ U.len (R.r i) := by
  apply le_trans _ (h.lin i).1
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (exp_pos _).le (h.scales i) 2) (exp_pos (-b)).le)
  rw [sq,← exp_add,← exp_add,exp_le_exp]
  linarith only [power_step hb (by decide : 100 < 200),hb,
    le_self_pow₀ (by linarith only [hb] : 1 ≤ b) (by decide : (100:ℕ) ≠ 0)]

lemma losses (h : Input C b R U F N) (hb : 100 ≤ b) :
    packLoss d k (b^12) (b^24) + tagLoss n k (b^24) < b^30 := by
  have he := h.data.central
  have hd := h.data.horiz
  have hn := h.n_le
  have hw : 0 ≤ b^24 := by positivity
  have hr : 0 ≤ b^12 := by positivity
  have ht : (k:ℝ)*((n:ℝ)+1) ≤ b*(b+1) := by gcongr
  unfold packLoss tagLoss
  linarith only [mul_le_mul_of_nonneg_right ht hw,mul_le_mul_of_nonneg_right he hr,
    mul_le_mul_of_nonneg_right hd hw,
    power_step hb (by decide : 26 < 30),power_step hb (by decide : 25 < 26),
    power_step hb (by decide : 13 < 25),one_le_pow₀
      (by linarith only [hb] : 1 ≤ b) (n:=13)]

lemma two_indices {S W : Finset ℕ} {x y : ℝ}
    (hl : x+y < b^30) (hs : (runLength b:ℝ) ≤ exp x*S.card)
    (hw : (S.card:ℝ) ≤ exp y*W.card) : ∃ s ∈ W, ∃ t ∈ W, t < s := by
  have hc : 1 < W.card := by
    by_contra! he
    have h₀ : (W.card:ℝ) ≤ 1 := by exact_mod_cast he
    have hh := (Nat.le_ceil (exp (b^30))).trans (hs.trans
      (mul_le_mul_of_nonneg_left (hw.trans (mul_le_of_le_one_right (exp_pos _).le h₀))
        (exp_pos _).le))
    rw [← exp_add,exp_le_exp] at hh
    exact hl.not_ge hh
  obtain ⟨s,t,hs,ht,hst⟩ := one_lt_card_iff.mp hc
  rcases hst.lt_or_gt with he|he
  · exact ⟨t,ht,s,hs,he⟩
  · exact ⟨s,hs,t,ht,he⟩

end DJ
end FourTerm
