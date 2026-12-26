module

public import FourTermBound.DVChangeLeft

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Signal
open Grid DJ Shifts
variable {n k d : ℕ} {β : Type} {s : Finset β} {F : Test d k}
  {a : β → ℝ} {X : β → Vec d} {Z : β → Vec k} {z : Vec k}
  {b r ε δ η : ℝ}

variable {x y w : Pair d k} {H : AddSubgroup (Vec k)}
  {m q : ℕ} {G : Law d k}

variable {B : ℝ}

lemma price (hb : 100 ≤ b) (hB : b ≤ B) :
    leftPrice b 0 * (conjugateCost b (exp B) * exp B) ≤ exp (12*B) := by
  have hp : 0 ≤ b := by linarith only [hb]
  have ht : 3 ≤ exp B := by linarith only [hb,hB,add_one_le_exp B]
  have he : b^2 * exp b ≤ exp (3*B) := by
    have h : b ≤ exp B := by linarith only [hB,add_one_le_exp B]
    refine (mul_le_mul (pow_le_pow_left₀ hp h 2) (exp_monotone hB)
      (exp_pos b).le (by positivity)).trans_eq ?_
    rw [sq,← exp_add,← exp_add]
    exact congrArg exp (by ring)
  have ha : leftPrice b 0 ≤ exp (5*B) := by
    have hh : 1+b^2*exp b ≤ exp (4*B) := by
      have hw : 1 ≤ exp (3*B) := one_le_exp (by linarith only [hB,hp])
      rw [show 4*B = B+3*B by ring,exp_add]
      linarith only [hw,he,mul_le_mul_of_nonneg_right ht (exp_pos (3*B)).le]
    rw [leftPrice,add_zero,mul_one,show 5*B = B+4*B by ring,exp_add]
    exact mul_le_mul (exp_monotone hB) hh (by positivity) (exp_pos _).le
  have hc : conjugateCost b (exp B) ≤ exp (5*B) := by
    have hw : 1 ≤ exp (4*B) := one_le_exp (by linarith only [hB,hp])
    have hm : b^2*exp b*exp B ≤ exp (4*B) := by
      rw [show 4*B = 3*B+B by ring,exp_add]
      exact mul_le_mul_of_nonneg_right he (exp_pos _).le
    rw [conjugateCost,show 5*B = B+4*B by ring,exp_add]
    linarith only [hw,hm,mul_le_mul_of_nonneg_right ht (exp_pos (4*B)).le]
  apply (mul_le_mul ha (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
    (by unfold conjugateCost; positivity) (exp_pos _).le).trans
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith only [hB,hp]

namespace Insertion
variable (A : Insertion F.G H m)

def Size (B : ℝ) := ∀ u : Vec m, ∀ t : ℝ, 0 ≤ t → Bounded u t →
  Bounded (A.J u).1 (exp B * t) ∧ Bounded (A.J u).2 (exp B * t)

lemma lipschitz (hb : 100 ≤ b) (hf : Data F b) (hB : b ≤ B)
    (hs : A.Size B) (e g R : Pair d k) (he : Bounded e.1 (exp B)) (hg : A.Compatible g)
    (u v : Vec m) (hε : 0 ≤ ε) (hu : Bounded (u-v) ε) :
    |(projected F H).read (A.place e g R u) - (projected F H).read (A.place e g R v)| ≤
      exp (12*B)*ε := by
  have ht := (A.translate e R hg (u-v) v).read F
  rw [sub_add_cancel] at ht
  rw [ht]
  obtain ⟨h₁,h₂⟩ := hs (u-v) ε hε hu
  obtain ⟨hu,hv⟩ := conjugate_cap (y:=A.J (u-v)) (x:=e) hf
    (mul_nonneg (exp_pos _).le hε) (exp_pos _).le he h₁ h₂
  have hp : 0 ≤ conjugateCost b (exp B) * (exp B * ε) := by unfold conjugateCost; positivity
  apply (change_at_left (x:=conjugate F.G e (A.J (u-v))) (data H hf) hp hu hv _).trans
  rw [← mul_assoc _ (exp B) ε,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (price hb hB) hε

end Insertion

end Signal
end FourTerm
