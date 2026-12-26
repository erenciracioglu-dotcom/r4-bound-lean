module

public import FourTermBound.DVColumnSlope
public import FourTermBound.DVLargeIndex

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace Cubes
namespace Count
open DM
variable {n j l m q : ℕ} {H G : AddSubgroup (Pt j)} {i : Fin j} {x : Pt j}
variable {L : ℕ} {b r : ℝ}
variable {F : Table n j → ℤ} {u : Fin n → Var j} {ε : ℝ}

def weak (b : ℝ) (L : ℕ) (F : Table n j → ℤ) (X : Table n j) :=
  |(F X:ℝ)| < exp (-(b^4))*(L:ℝ)^n

theorem Slope.slice (h : Slope F u) (hu : 1 ≤ |(F (testPoint u):ℝ)|)
    {V : Progressions n} (hv : Long V L b) (hb : 100 ≤ b)
    (hL : exp (b^3) ≤ L) (hj : j ≤ 3) (hn : n ≤ 12) :
    freq (cubes j V) (weak b L F) ≤ exp (-1000*b) := by
  have hp : 0 < (L:ℝ) := (exp_pos _).trans_le hL
  have he : 1 ≤ exp (-(b^3))*L := by
    rw [exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),one_mul]
    exact hL
  have hn' : (n:ℝ) ≤ 12 := by exact_mod_cast hn
  have ht : -(b^4) ≤ n*(-(b^3)) := by
    have h₀ : (n:ℝ) ≤ b := by linarith only [hn',hb]
    nlinarith only [mul_le_mul_of_nonneg_right h₀ (pow_nonneg (by linarith only [hb] : 0 ≤ b) 3)]
  apply (hv.compare hb (Nat.cast_pos.mp hp) hj _).trans
  have h' := h.small hu (exp_pos _) he
  rw [mul_pow,← exp_nat_mul] at h'
  apply (mul_le_mul_of_nonneg_left (le_trans (freq.mono ?_) h') (exp_pos _).le).trans
  · have hd : (n:ℝ)*2 ≤ exp b := by linarith only [hn',hb,add_one_le_exp b]
    rw [← mul_assoc (n:ℝ) 2]
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hd (exp_pos _).le)
      (exp_pos _).le).trans
    rw [← exp_add,← exp_add,exp_le_exp]
    have h₂ : 100*b ≤ b^2 := by nlinarith only [hb]
    have h₃ := mul_le_mul_of_nonneg_right hb (sq_nonneg b)
    nlinarith only [h₂,h₃,hb,mul_le_mul_of_nonneg_right hn' (show 0 ≤ b by linarith only [hb])]
  intro X _ hx
  exact lt_of_lt_of_le hx (mul_le_mul_of_nonneg_right (exp_monotone ht) (by positivity))

lemma change_entry (x : Col j) (k : Var j) (a c : ℤ) :
    Function.update x k a = Function.update x k c + (a-c) • unitAt k := by
  funext t
  by_cases ht : t=k <;> simp [ht,unitAt]

open Matrix

theorem slope_of_det {α : Type} [Fintype α] [DecidableEq α]
    (A : Table n j → Matrix α α ℤ) (u : Fin n → Var j)
    (h : ∀ X i, ∃ k : α, ∃ f : Col j →+ (α → ℤ),
      ∀ y, A (Function.update X i y) = (A X).updateCol k (f y)) :
    Slope (fun X => (A X).det) u := by
  intro X i a c
  obtain ⟨k,f,hf⟩ := h X i
  simp only [avg.reset,hf]
  rw [change_entry (X i) _ a c,map_add,map_zsmul,det_updateCol_add,det_updateCol_smul,
    add_sub_cancel_left]

end Count
end Cubes
end FourTerm
