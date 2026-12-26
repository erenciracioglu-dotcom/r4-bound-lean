module

public import FourTermBound.DVLinearChange
public import FourTermBound.DVAmplify

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

namespace DK
variable {B : ℝ} {I : Box} {p : ℕ} {Q : Quad I.n} {A : Fin I.n → Pt I.n}

lemma translation_cost {x y n : ℝ} (hx : 100 ≤ x) (hy : y ≤ x) (hn : 0 ≤ n) (h : n ≤ exp x) :
    8*(n^2 * (2*exp (-(10*x))*(4*exp x))) + 2*exp (-(10*x)) ≤ exp (-y)/2 := by
  have hs : n^2 * exp x ≤ exp (3*x) := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn h 2) (exp_pos _).le).trans
    rw [sq,← exp_add,← exp_add,exp_le_exp]
    linarith only
  have hr : 64*(n^2*exp x)+2 ≤ 66*exp (3*x) := by
    linarith only [hs,add_one_le_exp (3*x),hx]
  have ht : 132*exp (-(10*x)+3*x) ≤ exp (-y) := by
    apply le_trans (mul_le_mul_of_nonneg_right
      (show 132 ≤ exp (7*x-y) by linarith only [hx,hy,add_one_le_exp (7*x-y)])
      (exp_pos _).le)
    rw [← exp_add,exp_le_exp]
    linarith only
  rw [exp_add] at ht
  linarith only [mul_le_mul_of_nonneg_left hr (exp_pos (-(10*x))).le,ht]

lemma Approx.linear (h : Approx I Q (exp (B^6)) p A)
    (hB : 100 ≤ B) (hn : (I.n:ℝ) ≤ B) (hi : I.Long (B^10))
    (hb : exp (-(B^3)) ≤ bias I Q) :
    LinearApprox I Q (exp (B^7)) p := by
  intro i
  have hh : 0 < (I.H i:ℝ) := by exact_mod_cast I.pos i
  have hu : 1 ≤ B := by linarith only [hB]
  have hx := hB.trans (le_self_pow₀ hu (by decide : (6:ℕ) ≠ 0))
  have hn' := hn.trans ((le_self_pow₀ hu (by decide : (6:ℕ) ≠ 0)).trans
    (show B^6 ≤ exp (B^6) by linarith only [add_one_le_exp (B^6)]))
  have ht := translation_cost hx (pow_le_pow_right₀ hu (by decide : 3 ≤ 6))
    (Nat.cast_nonneg _) hn'
  let ε := exp (-(10*B^6))
  have he : ε ≤ 1 := exp_le_one_iff.mpr (by linarith only [hx])
  have hX : 2*p ≤ ε*I.H i := by
    apply le_trans (mul_le_mul (show 2 ≤ exp 1 by linarith only [add_one_le_exp 1])
      h.bound (Nat.cast_nonneg _) (exp_pos _).le)
    rw [← exp_add,← log_le_log_iff (exp_pos _) (mul_pos (exp_pos _) hh),log_exp,
      log_mul (exp_pos _).ne' hh.ne',log_exp]
    linarith only [hi i,power_step hB (by decide : 6 < 10),hx]
  have hm (m : ℕ) (hd : p ∣ m) (h' : (m:ℝ) ≤ ε*I.H i) : |residual (m*Q.l i)| ≤ 1/8 := by
    have ha := (h.mult_error hb hd (exp_pos _).le he h').trans ht
    apply le_of_mul_le_mul_right _ (exp_pos (-(B^3)))
    linarith only [ha]
  obtain ⟨b,hb'⟩ := amplify h.pos hX hm
  refine ⟨b,?_⟩
  rw [le_div_iff₀ hh]
  apply le_trans _ (exp_monotone (show 10*B^6 ≤ B^7 from by
    linarith only [power_step hB (by decide : 6 < 7),hx]))
  rw [show exp (10*B^6) = 1/ε by rw [show ε = exp (-(10*B^6)) by rfl, exp_neg,
    one_div,inv_inv],le_div_iff₀ (exp_pos _)]
  convert hb' using 1
  ring

theorem ordinary {C : ℕ} (hC : 100 ≤ C) : Ordinary C := by
  intro B I Q hc hn hi hb
  have hB : 100 ≤ B := le_trans (by exact_mod_cast hC : (100:ℝ) ≤ C) hc
  obtain ⟨p,A,h⟩ := quadratic_bias hB hn hi hb
  have he := exp_monotone (pow_le_pow_right₀ (by linarith only [hB] : 1 ≤ B)
    (by decide : 6 ≤ 7))
  refine ⟨p,A,⟨h.pos,h.bound.trans he,?_⟩,h.linear hB hn hi hb⟩
  exact fun i j => (h.close i j).trans (div_le_div_of_nonneg_right he (by positivity))

end DK
end FourTerm
