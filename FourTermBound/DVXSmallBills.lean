module

public import FourTermBound.DVXFirstLongNoise

@[expose] public section

/-!
# Four small bills for the final step

Written by Claude (step C7 for `SampleContacts`, layer A of the final step).
Statements between numbers that `window_contacts` asks for in a form tied to
a window, here in a form tied to numbers only:

* `section_two_size`: the condition `hsize` with `bb := P` and
  `c₂ := 2 * exp (-(3 * (Cc + 1)))`, from `1000 ≤ P` and `3 * (Cc + 1) + 2 ≤ P`;
* `loss_mono`: the condition `hloss` for a number of variables `n` and a
  constant `Cw` follows from the same condition for larger ones;
* `tiny_bound`: the condition `htiny` from a bound for the dimension and
  `100 * (12 * Bd) * (1 + Dm) + 1 ≤ bx^5`;
* `price_le`: the price of a list of partners is monotone in its three
  whole numbers.
-/

noncomputable section

namespace FourTerm

open Real Finset
open scoped Classical

set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Smoothing Local
attribute [local irreducible] K E B P T rank

namespace DX

open DN DN.LiftLaw DP DT Cubes Cubes.Count DH

/-- The condition `hsize` of `window_contacts` with `bb := Pp` and
`c₂ := 2 * exp (-(3 * (Cc + 1)))`. -/
lemma section_two_size {Pp Cc : ℝ} (hP : 1000 ≤ Pp) (hC : 3*(Cc+1) + 2 ≤ Pp) :
    exp (-(3*(Cc+1))) + 2*exp (-Pp) + exp (14*Pp*Pp) * exp (-(Pp^7)) <
      2*exp (-(3*(Cc+1))) := by
  have hP0 : 0 ≤ Pp := by linarith only [hP]
  have h5 : (15:ℝ) ≤ Pp^5 := by
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000) hP 5
    norm_num at h
    linarith only [h]
  have hPP : 0 ≤ Pp*Pp := mul_self_nonneg Pp
  have e7 : Pp^7 = Pp*Pp*Pp^5 := by ring
  have h7 : 15*(Pp*Pp) ≤ Pp^7 := by
    rw [e7,mul_comm 15]
    exact mul_le_mul_of_nonneg_left h5 hPP
  have hP2 : Pp ≤ Pp*Pp := by
    have h := mul_le_mul_of_nonneg_right hP hP0
    linarith only [h,hP0]
  have hx : exp (14*Pp*Pp) * exp (-(Pp^7)) ≤ exp (-Pp) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [h7,hP2])
  have h4 : (4:ℝ) ≤ exp 2 := by
    have h2 : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
    have e : exp 2 = exp 1 * exp 1 := by
      rw [← exp_add]
      norm_num
    rw [e]
    nlinarith only [h2]
  have he : exp 2 * exp (-Pp) ≤ exp (-(3*(Cc+1))) := by
    rw [← exp_add]
    exact exp_monotone (by linarith only [hC])
  have hpos : 0 < exp (-Pp) := exp_pos _
  have h6 : 4*exp (-Pp) ≤ exp 2 * exp (-Pp) := mul_le_mul_of_nonneg_right h4 hpos.le
  linarith only [hx,he,hpos,h6]

/-- The loss condition of the partner models is monotone: it passes from a
larger number of variables and a larger constant to smaller ones. -/
lemma loss_mono {n Bn Cw Cb M θ : ℝ} (hn0 : 0 ≤ n) (hn : n ≤ Bn) (hC : 0 < Cw)
    (hCb : Cw ≤ Cb) (hM : 0 < M) (hθ : 0 ≤ θ)
    (h : Bn/M + Cb*(16*Bn/M) ≤ θ/(16*Cb)) :
    n/M + Cw*(16*n/M) ≤ θ/(16*Cw) := by
  have h1 : n/M ≤ Bn/M := div_le_div_of_nonneg_right hn hM.le
  have h2 : 16*n/M ≤ 16*Bn/M := div_le_div_of_nonneg_right (by linarith only [hn]) hM.le
  have h20 : 0 ≤ 16*n/M := div_nonneg (by linarith only [hn0]) hM.le
  have h3 : Cw*(16*n/M) ≤ Cb*(16*Bn/M) :=
    mul_le_mul hCb h2 h20 (by linarith only [hC,hCb])
  have h5 := one_div_le_one_div_of_le (by linarith only [hC] : (0:ℝ) < 16*Cw)
    (by linarith only [hCb] : 16*Cw ≤ 16*Cb)
  have h4 : θ/(16*Cb) ≤ θ/(16*Cw) := by
    rw [div_eq_mul_one_div θ (16*Cb),div_eq_mul_one_div θ (16*Cw)]
    exact mul_le_mul_of_nonneg_left h5 hθ
  linarith only [h1,h3,h4,h]

/-- The condition `htiny` of `window_contacts` from a bound `Dm` for the
dimension. -/
lemma tiny_bound {Bd Dm bx : ℝ} {Dn : ℕ} (hBd : 0 ≤ Bd) (hD : (Dn:ℝ) ≤ Dm)
    (hx : 100*(12*Bd)*(1 + Dm) + 1 ≤ bx^5) :
    DI.threshold bx ≤ Signal.tiny (12*Bd) Dn / 2 := by
  unfold DI.threshold Signal.tiny
  have h1 : 100*(12*Bd)*(1+(Dn:ℝ)) ≤ 100*(12*Bd)*(1+Dm) :=
    mul_le_mul_of_nonneg_left (by linarith only [hD]) (by linarith only [hBd])
  have h2 : exp (-(bx^5)) ≤ exp (-(100*(12*Bd)*(1+(Dn:ℝ))) + -1) :=
    exp_monotone (by linarith only [h1,hx])
  rw [exp_add] at h2
  have h2e : (2:ℝ) ≤ exp 1 := by linarith only [add_one_le_exp (1:ℝ)]
  have e : exp (-1) * exp 1 = 1 := by
    rw [← exp_add]
    norm_num
  have hm := mul_le_mul_of_nonneg_left h2e (exp_pos (-1)).le
  have h3 : exp (-1) ≤ 1/2 := by linarith only [hm,e]
  have h4 := mul_le_mul_of_nonneg_left h3 (exp_pos (-(100*(12*Bd)*(1+(Dn:ℝ))))).le
  linarith only [h2,h4]

/-- The price of a list of partners is monotone in its three whole numbers. -/
lemma price_le {d' f' k' : ℕ} {b Fm L : ℝ} (hd : (d':ℝ) ≤ b) (hk : (k':ℝ) ≤ b)
    (hf : (f':ℝ) ≤ Fm) (hL : 0 ≤ L) :
    DH.Catalogue.price d' f' k' L ≤ b*(b+Fm)^2*(3*L) := by
  unfold DH.Catalogue.price
  have hd0 : (0:ℝ) ≤ d' := Nat.cast_nonneg _
  have hf0 : (0:ℝ) ≤ f' := Nat.cast_nonneg _
  have hk0 : (0:ℝ) ≤ k' := Nat.cast_nonneg _
  have hb0 : 0 ≤ b := hk0.trans hk
  have hsq : ((d':ℝ)+f')^2 ≤ (b+Fm)^2 :=
    pow_le_pow_left₀ (by linarith only [hd0,hf0]) (by linarith only [hd,hf]) 2
  exact mul_le_mul (mul_le_mul hk hsq (sq_nonneg _) hb0) le_rfl (by linarith only [hL])
    (mul_nonneg hb0 (sq_nonneg _))

end DX
end FourTerm
