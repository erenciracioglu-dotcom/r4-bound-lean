module

public import FourTermBound.DVPrepCost

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
open Grid
variable {d m n r : ℕ} {k : ℝ} {I J : Box} {S : Frame d}

lemma step_volume (hk : 100 ≤ k) (hn : (n:ℝ)+1 ≤ k) (hr : r ≤ n+1)
    (hl : log (2*(m:ℝ)) ≤ k^3) :
    n*log (2*(m:ℝ)) + shiftLoss (n+1) (stepWidth k) + r*k^10 ≤ k^12 := by
  have h₁ : 1 ≤ k := by linarith only [hk]
  have h₂ : (r:ℝ) ≤ k := by exact (by exact_mod_cast hr : (r:ℝ) ≤ (n:ℝ)+1).trans hn
  have h₃ : log (4*((n:ℝ)+1+1)/stepWidth k) ≤ k^4 := by
    rw [stepWidth,log_div (by positivity) (exp_pos _).ne',log_exp]
    linarith only [hn,hk,log_le_sub_one_of_pos (by positivity : 0 < 4*((n:ℝ)+1+1)),
      power_step hk (by decide : 3 < 4),le_self_pow₀ h₁ (by decide : (3:ℕ) ≠ 0)]
  have h₄ : n*log (2*(m:ℝ)) ≤ k^4 := by
    rw [show (4:ℕ) = 3+1 from rfl,pow_succ']
    exact (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (by linarith only [hn]) (by positivity))
  have h₅ : shiftLoss (n+1) (stepWidth k) ≤ k^5 := by
    rw [shiftLoss,Nat.cast_add,Nat.cast_one,show (5:ℕ) = 4+1 from rfl,pow_succ']
    exact (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans (mul_le_mul_of_nonneg_right hn
      (by positivity))
  have h₆ : r*k^10 ≤ k^11 := by
    rw [show (11:ℕ) = 10+1 from rfl,pow_succ' k 10]
    exact mul_le_mul_of_nonneg_right h₂ (by positivity)
  linarith only [h₄,h₅,h₆,power_step hk (by decide : 11 < 12),
    pow_le_pow_right₀ h₁ (by decide : 4 ≤ 11),pow_le_pow_right₀ h₁ (by decide : 5 ≤ 11),
    one_le_pow₀ h₁ (n:=11)]

def pull (U : Fiber I d) (j : Cut J I) : Fiber J d := ⟨U.W,pullList U.C j,U.ctr⟩

lemma Supported.pull {U : Fiber I d} (h : Supported S U k) (j : Cut J I) :
    Supported S (DK.pull U j) k := by
  refine ⟨h.space,h.good,?_⟩
  intro x
  have he : value (DK.pull U j).C x = value U.C (j.atPt x) := by
    funext i
    exact Quad.pull_eval _ _ _
  rw [he]
  exact h.inside _

lemma reward_fiber (U : Fiber I d) (j : Cut J I) (f : Pt I.n → ℝ) (w t g : ℝ)
    (x : Pt J.n) :
    reward (f ∘ j.atPt) (pull U j).centered w t g x = reward f U.centered w t g (j.atPt x) := by
  simp only [reward,Near,pull,pullList,Fiber.centered,Quad.minus_eval,Quad.pull_eval,Function.comp_apply]

theorem retain {U : Fiber I d} (h : Supported S U k) {f : Pt I.n → ℝ}
    {w t g c : ℝ} (ha : c < avg I.sites (reward f U.centered w t g)) :
    ∃ (J : Box) (j : Cut J I) (V : Fiber J d),
      J.n ≤ I.n ∧ I.volume - I.n*k^10 ≤ J.volume ∧ J.Long (k^10) ∧
      Supported S V k ∧ c < avg J.sites (reward (f ∘ j.atPt) V.centered w t g) := by
  rw [avg,lt_div_iff₀ I.real_card] at ha
  obtain ⟨j,hj⟩ := I.freeze (I.keep (k^10)) _ c ha
  refine ⟨_,j,pull U j,I.part_n _,I.keep_volume _ (by positivity),I.keep_long _,
    h.pull j,?_⟩
  rw [avg,lt_div_iff₀ (Box.real_card _)]
  simpa only [reward_fiber] using hj

end DK
end FourTerm
