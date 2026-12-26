module

public import FourTermBound.DVHeight

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384


open Grid Smoothing
namespace DQ
variable {x : ℝ} {p e a r : ℕ}

theorem height_budget (hx : 100 ≤ x) (hp : p.Prime) (ha : (a:ℝ) ≤ x^3) :
    floorCharge x p a + 2/(p:ℝ)^2 ≤ exp (fee x p) := by
  have hh : 2 ≤ (p:ℝ) := by exact_mod_cast hp.two_le
  have hr : 2/(p:ℝ)^2 ≤ fracCost p - fracCost (p+1) := by
    rw [frac_diff,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have h₀ : 1 ≤ x := by linarith only [hx]
  have h₁ : (x^120)^(a+1) ≤ exp (x^10) := by
    have ht : x ≤ exp x := by linarith only [add_one_le_exp x]
    apply (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) ht 120) (a+1)).trans
    rw [← exp_nat_mul,← exp_nat_mul,exp_le_exp,Nat.cast_add,Nat.cast_one]
    have he : (a:ℝ)+1 ≤ x^4 := by
      linarith only [ha,power_step hx (by decide : 3 < 4),one_le_pow₀ h₀ (n:=3)]
    have he' : ((120:ℕ):ℝ) * x ≤ x^3 := by
      norm_num
      nlinarith only [hx,power_step hx (by decide : 2 < 3)]
    apply (mul_le_mul he he' (by positivity) (by positivity)).trans
    rw [← pow_add]
    exact pow_le_pow_right₀ h₀ (by decide)
  have h₂ : floorCharge x p a ≤ exp (if (p:ℝ) ≤ x^120 then x^10 else 0) := by
    unfold floorCharge
    split
    · exact h₁
    · rw [exp_zero]
  rw [fee,exp_add]
  apply le_trans _ (mul_le_mul (add_one_le_exp _) h₂ (zero_le_one.trans (floor_one hx))
    (exp_pos _).le)
  rw [add_mul,one_mul,add_comm]
  exact add_le_add_left (hr.trans (le_mul_of_one_le_right ((by positivity :
    0 ≤ 2/(p:ℝ)^2).trans hr) (floor_one hx))) _

variable {j s n d k : ℕ} {D : System j s n a d k} {W : Inverse D}

def WithTail (W : Inverse D) (p e : ℕ) :=
  ∃ (P : Plan W (p^e)) (H : Pt D.m → ℕ),
    (∀ t, H t ≤ e) ∧
    (∀ t, P.g t ≤ (p^e).gcd D.h ^ (2*a) * p^(H t)) ∧
    Tail (cube D.m (p^e)) p a (a+(d+k)) H

theorem WithTail.prime (h : WithTail W p e) (hx : 100 ≤ x) (hp : p.Prime)
    (ha : 0 < a) (hr : ((a+(d+k):ℕ):ℝ) ≤ x^3) :
    ∃ P : Plan W (p^e), P.weight ≤ ((p^e).gcd D.h:ℝ)^(2*a*(a+1)) * exp (fee x p) := by
  obtain ⟨P,H,he,hg,ht⟩ := h
  have ha' : (a:ℝ) ≤ x^3 := (Nat.cast_le.mpr (Nat.le_add_right _ _)).trans hr
  have hm := (local_average (cube_nonempty _ (pow_pos hp.pos e)) hx hp ha
    (Nat.le_add_right _ _) hr ht (fun t _ => he t)).trans (height_budget hx hp ha')
  refine ⟨P,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [← avg.mul]
  apply avg.mono
  intro t _
  rw [pow_mul _ (2*a),← mul_pow]
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hg t) _

end DQ
end FourTerm
